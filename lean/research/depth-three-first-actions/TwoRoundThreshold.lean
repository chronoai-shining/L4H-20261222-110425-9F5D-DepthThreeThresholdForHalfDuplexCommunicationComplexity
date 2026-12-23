import TwoRoundMixed
import OneRound
import OneRoundLocal

namespace HalfDuplexReview

variable {X Y Z : Type}

def extendAlice (p : X → Prop) [DecidablePred p] :
    ClassicalProtocol {x // p x} Y Z → ClassicalProtocol X Y Z
  | .leaf z => .leaf z
  | .alice send next =>
    .alice (fun x => if h : p x then send ⟨x,h⟩ else false) (fun b => extendAlice p (next b))
  | .bob send next => .bob send (fun b => extendAlice p (next b))

theorem extendAlice_depth (p : X → Prop) [DecidablePred p]
    (P : ClassicalProtocol {x // p x} Y Z) :
    (extendAlice p P).depth=P.depth := by
  induction P <;> simp [extendAlice,ClassicalProtocol.depth, *]

theorem extendAlice_eval (p : X → Prop) [DecidablePred p]
    (P : ClassicalProtocol {x // p x} Y Z) (x : {x // p x}) (y : Y) :
    (extendAlice p P).eval x.val y=P.eval x y := by
  induction P <;> simp [extendAlice,ClassicalProtocol.eval,x.property, *]

def flipTree : ClassicalProtocol X Y Z → ClassicalProtocol Y X Z
  | .leaf z => .leaf z
  | .alice send next => .bob send (fun b => flipTree (next b))
  | .bob send next => .alice send (fun b => flipTree (next b))

theorem flipTree_depth (P : ClassicalProtocol X Y Z) : (flipTree P).depth=P.depth := by
  induction P <;> simp [flipTree,ClassicalProtocol.depth, *]

theorem flipTree_eval (P : ClassicalProtocol X Y Z) (x : X) (y : Y) :
    (flipTree P).eval y x=P.eval x y := by
  induction P <;> simp [flipTree,ClassicalProtocol.eval, *]

theorem classicalComputes_flip {f : X → Y → Z} {h : ℕ} (hc : ClassicalComputes f h) :
    ClassicalComputes (fun y x => f x y) h := by
  obtain ⟨P,hP,hf⟩ := hc
  refine ⟨flipTree P,?_,fun y x => (flipTree_eval P x y).trans (hf x y)⟩
  rwa [flipTree_depth]

abbrev slice (P : HalfDuplexProtocol X Y Z) (a : Bool) := {x : X // P.aliceAct [] x = .send a}

private theorem classical_two_alice_speaks [Nonempty Z]
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : TwoCorrect P f)
    (hs : ∀ x, ∃ a, P.aliceAct [] x=.send a) :
    ClassicalComputes f 2 := by
  classical
  have hslices (a : Bool) : ClassicalComputes (fun (x : slice P a) y => f x.val y) 1 := by
    let firstB (y : Y) := localEvent (P.bobAct [] y) a
    apply classical_of_local_one_round
      (a := fun (x : slice P a) => P.aliceAct [.sent a] x.val)
      (b := fun y => P.bobAct [firstB y] y)
      (A := fun _ e => P.aliceOut [.sent a,e])
      (B := fun y e => P.bobOut [firstB y,e])
    intro x y u v
    have he : P.aliceAct [] x.val=.send a := x.property
    simpa [initialA,initialB,nextA,nextB,he,localEvent,wire,firstB] using
      h x.val y (false,false) (u,v)
  choose Q hQ hEval using hslices
  let bitOf (x : X) := wire (P.aliceAct [] x) false
  have hb (x : X) : P.aliceAct [] x=.send (bitOf x) := by
    obtain ⟨b,he⟩ := hs x
    simp [bitOf,he,wire]
  let R (a : Bool) := extendAlice (fun x => P.aliceAct [] x=.send a) (Q a)
  have hR (a : Bool) : (R a).depth≤1 := by
    dsimp only [R]
    rw [extendAlice_depth]
    exact hQ a
  refine ⟨.alice bitOf R,?_,fun x y => ?_⟩
  · change max (R false).depth (R true).depth+1≤2
    have hh := max_le (hR false) (hR true)
    omega
  · let x' : slice P (bitOf x) := ⟨x,hb x⟩
    change (R (bitOf x)).eval x y=f x y
    exact (extendAlice_eval _ (Q (bitOf x)) x' y).trans (hEval (bitOf x) x' y)

theorem halfDuplex_two_classical [Nonempty Z] {f : X → Y → Z}
    (hh : HalfDuplexComputes f 2) : ClassicalComputes f 2 := by
  classical
  obtain ⟨P,hP⟩ := hh
  have h := twoCorrect_of_runs hP
  by_cases ha : ∃ x, P.aliceAct [] x=.receive
  · by_cases hb : ∃ y, P.bobAct [] y=.receive
    · obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      exact classical_two_when_both_can_receive h hx hy
    · have hs (y : Y) : ∃ b, (flip P).aliceAct [] y=.send b := by
        cases he : P.bobAct [] y with
        | receive => exact (hb ⟨y,he⟩).elim
        | send b => exact ⟨b,he⟩
      exact classicalComputes_flip (classical_two_alice_speaks h.flip hs)
  · apply classical_two_alice_speaks h
    intro x
    cases hx : P.aliceAct [] x with
    | receive => exact (ha ⟨x,hx⟩).elim
    | send a => exact ⟨a,rfl⟩

theorem classicalComplexity_eq_halfDuplex_of_le_two [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (f : X → Y → Z)
    (h : halfDuplexComplexity f≤2) : classicalComplexity f=halfDuplexComplexity f := by
  by_cases h' : halfDuplexComplexity f≤1
  · exact classicalComplexity_eq_halfDuplex_of_le_one f h'
  have he : halfDuplexComplexity f=2 := by omega
  have hC := classicalComputes_some f
  have hH : Set.Nonempty {h | HalfDuplexComputes f h} :=
    ⟨classicalComplexity f, classical_translates_halfDuplex (Nat.sInf_mem hC)⟩
  have hc : HalfDuplexComputes f (halfDuplexComplexity f) := Nat.sInf_mem hH
  rw [he] at hc
  refine le_antisymm ?_ (Nat.sInf_le (classical_translates_halfDuplex (Nat.sInf_mem hC)))
  change classicalComplexity f ≤ halfDuplexComplexity f
  rw [he]
  exact Nat.sInf_le (halfDuplex_two_classical hc)

end HalfDuplexReview
