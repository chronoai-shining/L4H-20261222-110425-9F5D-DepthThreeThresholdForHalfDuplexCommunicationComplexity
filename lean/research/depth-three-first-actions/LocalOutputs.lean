import TwoRoundThreshold

namespace HalfDuplexReview

variable {X Y Z : Type}

def eventAction : HalfDuplexEvent → HalfDuplexAction
  | .sent b => .send b
  | .received _ => .receive

@[simp] theorem eventAction_localEvent (a : HalfDuplexAction) (b : Bool) :
    eventAction (localEvent a b) = a := by cases a <;> rfl

theorem flipRun (P : HalfDuplexProtocol X Y Z) (x : X) (y : Y)
    (adv : ℕ → Bool × Bool) (n : ℕ) :
    halfDuplexRun (flip P) y x (fun k => (adv k).swap) n =
      (halfDuplexRun P x y adv n).swap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [halfDuplexRun, halfDuplexRun, ih]
    simp only [round_local]
    rfl

theorem spliceAlice (P : HalfDuplexProtocol X Y Z) (x x' : X) (y y' : Y)
    (adv adv' : ℕ → Bool × Bool) (n : ℕ)
    (h : (halfDuplexRun P x y adv n).1 = (halfDuplexRun P x' y' adv' n).1) :
    halfDuplexRun P x' y adv n = halfDuplexRun P x y adv n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let u := halfDuplexRun P x y adv n
    let v := halfDuplexRun P x' y' adv' n
    let e := localEvent (P.aliceAct u.1 x) (wire (P.bobAct u.2 y) (adv n).1)
    let e' := localEvent (P.aliceAct v.1 x') (wire (P.bobAct v.2 y') (adv' n).1)
    have hlast : u.1 ++ [e] = v.1 ++ [e'] := by
      simpa only [halfDuplexRun, round_local, u, v, e, e'] using h
    have hparts : u.1 = v.1 ∧ e = e' := by
      have hr := congrArg List.reverse hlast
      exact And.comm.mp (by simpa using hr)
    have hrun := ih hparts.1
    have hact : P.aliceAct u.1 x = P.aliceAct u.1 x' := by
      have he := congrArg eventAction hparts.2
      simpa only [e, e', eventAction_localEvent, ← hparts.1] using he
    simp only [halfDuplexRun, hrun, ← hact, u]

theorem spliceBob (P : HalfDuplexProtocol X Y Z) (x x' : X) (y y' : Y)
    (adv adv' : ℕ → Bool × Bool) (n : ℕ)
    (h : (halfDuplexRun P x y adv n).2 = (halfDuplexRun P x' y' adv' n).2) :
    halfDuplexRun P x y' adv n = halfDuplexRun P x y adv n := by
  -- The second run used by the splice can come from any Alice input.
  have hs := spliceAlice (flip P) y y' x x' (fun k => (adv k).swap)
    (fun k => (adv' k).swap) n (by rw [flipRun, flipRun]; exact h)
  simp only [flipRun] at hs
  exact Prod.swap_inj.mp hs

theorem global_of_local [Nonempty Z] (P : HalfDuplexProtocol X Y Z)
    (A : X → List HalfDuplexEvent → Z) (B : Y → List HalfDuplexEvent → Z)
    {f : X → Y → Z} {n : ℕ}
    (h : ∀ x y adv, A x (halfDuplexRun P x y adv n).1 = f x y ∧
      B y (halfDuplexRun P x y adv n).2 = f x y) : HalfDuplexComputes f n := by
  classical
  let relA (t : List HalfDuplexEvent) (x : X) := ∃ y adv, (halfDuplexRun P x y adv n).1 = t
  let relB (t : List HalfDuplexEvent) (y : Y) := ∃ x adv, (halfDuplexRun P x y adv n).2 = t
  let valA (t : List HalfDuplexEvent) :=
    if ht : ∃ x, relA t x then A (Classical.choose ht) t else Classical.arbitrary Z
  let valB (t : List HalfDuplexEvent) :=
    if ht : ∃ y, relB t y then B (Classical.choose ht) t else Classical.arbitrary Z
  let Q := { P with aliceOut := valA, bobOut := valB }
  have hQ (x y adv k) : halfDuplexRun Q x y adv k = halfDuplexRun P x y adv k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [halfDuplexRun, ih, Q]
  refine ⟨Q, fun x y adv => ?_⟩
  rw [hQ]
  constructor
  · let t := (halfDuplexRun P x y adv n).1
    have ht : ∃ a, relA t a := ⟨x, y, adv, rfl⟩
    have hv : valA t = A (Classical.choose ht) t := by simp [valA, ht]
    obtain ⟨y', adv', hw⟩ := Classical.choose_spec ht
    have he := spliceAlice P x _ y y' adv adv' n hw.symm
    have ha := (h (Classical.choose ht) y adv).1
    have hb := (h (Classical.choose ht) y adv).2
    rw [he] at ha hb
    exact hv.trans (ha.trans (hb.symm.trans (h x y adv).2))
  · let t := (halfDuplexRun P x y adv n).2
    have ht : ∃ b, relB t b := ⟨y, x, adv, rfl⟩
    have hv : valB t = B (Classical.choose ht) t := by simp [valB, ht]
    obtain ⟨x', adv', hw⟩ := Classical.choose_spec ht
    have he := spliceBob P x x' y _ adv adv' n hw.symm
    have ha := (h x (Classical.choose ht) adv).1
    have hb := (h x (Classical.choose ht) adv).2
    rw [he] at ha hb
    exact hv.trans (hb.trans (ha.symm.trans (h x y adv).1))

end HalfDuplexReview
