import LocalOutputs

namespace HalfDuplexReview

variable {X Y Z : Type}

def CorrectAt (P : HalfDuplexProtocol X Y Z) (f : X → Y → Z) (n : ℕ) : Prop :=
  ∀ x y adv, P.aliceOut (halfDuplexRun P x y adv n).1 = f x y ∧
    P.bobOut (halfDuplexRun P x y adv n).2 = f x y

theorem CorrectAt.flip {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} {n : ℕ}
    (h : CorrectAt P f n) : CorrectAt (HalfDuplexReview.flip P) (fun y x => f x y) n := by
  intro y x adv
  have hr := flipRun P x y (fun k => (adv k).swap) n
  simp only [Prod.swap_swap] at hr
  rw [hr]
  exact (h x y (fun k => (adv k).swap)).symm

theorem classical_three_of_first_views [Nonempty Z]
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : CorrectAt P f 3)
    (root : X → Bool) (firstA : X → HalfDuplexEvent) (firstB : Bool → Y → HalfDuplexEvent)
    (hfirst : ∀ x y, ∃ adv, halfDuplexRound (P.aliceAct [] x) (P.bobAct [] y) adv =
      (firstA x, firstB (root x) y)) : ClassicalComputes f 3 := by
  classical
  have hc (b : Bool) : ClassicalComputes (fun (x : {x // root x = b}) y => f x.val y) 2 := by
    let Q : HalfDuplexProtocol {x // root x = b} Y Z :=
      ⟨fun t x => P.aliceAct (firstA x.val :: t) x.val, fun t y => P.bobAct (firstB b y :: t) y,
        P.aliceOut, P.bobOut⟩
    apply halfDuplex_two_classical
    apply global_of_local Q (fun x t => P.aliceOut (firstA x.val :: t))
      (fun y t => P.bobOut (firstB b y :: t))
    intro x y adv
    obtain ⟨u, hu⟩ := hfirst x.val y
    simp only [x.property] at hu
    let fullAdv : ℕ → Bool × Bool
      | 0 => u
      | k+1 => adv k
    have hr (n : ℕ) : halfDuplexRun P x.val y fullAdv (n+1) =
        (firstA x.val :: (halfDuplexRun Q x y adv n).1,
          firstB b y :: (halfDuplexRun Q x y adv n).2) := by
      induction n with
      | zero =>
        let e := halfDuplexRound (P.aliceAct [] x.val) (P.bobAct [] y) u
        change ([e.1], [e.2]) = ([firstA x.val], [firstB b y])
        rw [show e = (firstA x.val, firstB b y) from hu]
      | succ n ih =>
        rw [halfDuplexRun, ih]
        conv_rhs => simp only [halfDuplexRun]
        rfl
    have hh := h x.val y fullAdv
    rw [hr 2] at hh
    exact hh
  choose Q hQ hEval using hc
  let R (b : Bool) := extendAlice (fun x => root x = b) (Q b)
  have hR (b : Bool) : (R b).depth ≤ 2 := by
    simpa only [R, extendAlice_depth] using hQ b
  refine ⟨.alice root R, ?_, fun x y => ?_⟩
  · change max (R false).depth (R true).depth + 1 ≤ 3
    have hh := max_le (hR false) (hR true)
    omega
  · let x' : {a // root a = root x} := ⟨x, rfl⟩
    exact (extendAlice_eval _ (Q (root x)) x' y).trans (hEval (root x) x' y)

theorem classical_three_when_alice_always_sends [Nonempty Z]
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : CorrectAt P f 3)
    (hs : ∀ x, P.aliceAct [] x ≠ .receive) : ClassicalComputes f 3 := by
  apply classical_three_of_first_views h (fun x => wire (P.aliceAct [] x) false)
    (fun x => .sent (wire (P.aliceAct [] x) false)) (fun b y => localEvent (P.bobAct [] y) b)
  intro x y
  refine ⟨(false,false), ?_⟩
  rw [round_local]
  cases ha : P.aliceAct [] x with
  | receive => exact (hs x ha).elim
  | send a => rfl

theorem classical_three_when_bob_sends_one_bit [Nonempty Z]
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : CorrectAt P f 3)
    (q : Bool) (hs : ∀ y b, P.bobAct [] y = .send b → b = q) : ClassicalComputes f 3 := by
  apply classical_three_of_first_views h (fun x => wire (P.aliceAct [] x) false)
    (fun x => localEvent (P.aliceAct [] x) q) (fun b y => localEvent (P.bobAct [] y) b)
  intro x y
  refine ⟨(q,false), ?_⟩
  rw [round_local]
  have hw : wire (P.bobAct [] y) q = q := by
    cases hb : P.bobAct [] y with
    | receive => rfl
    | send b => exact hs y b hb
  rw [hw]

theorem classical_three_when_alice_omits_action [Nonempty Z]
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : CorrectAt P f 3)
    (a : HalfDuplexAction) (hs : ∀ x, P.aliceAct [] x ≠ a) : ClassicalComputes f 3 := by
  cases a with
  | receive => exact classical_three_when_alice_always_sends h hs
  | send b =>
    apply classicalComputes_flip (classical_three_when_bob_sends_one_bit h.flip (!b) ?_)
    intro x c hc
    have hne : c ≠ b := fun he => hs x (he ▸ hc)
    cases b <;> cases c <;> simp_all

theorem classical_three_when_bob_omits_action [Nonempty Z]
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : CorrectAt P f 3)
    (a : HalfDuplexAction) (hs : ∀ y, P.bobAct [] y ≠ a) : ClassicalComputes f 3 :=
  classicalComputes_flip (classical_three_when_alice_omits_action h.flip a hs)

theorem full_first_actions_of_depth_three_gap [Nonempty Z]
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : CorrectAt P f 3)
    (gap : ¬ ClassicalComputes f 3) :
    Function.Surjective (P.aliceAct []) ∧ Function.Surjective (P.bobAct []) := by
  classical
  constructor
  · intro a
    by_contra! he
    exact gap (classical_three_when_alice_omits_action h a he)
  · intro a
    by_contra! he
    exact gap (classical_three_when_bob_omits_action h a he)

end HalfDuplexReview
