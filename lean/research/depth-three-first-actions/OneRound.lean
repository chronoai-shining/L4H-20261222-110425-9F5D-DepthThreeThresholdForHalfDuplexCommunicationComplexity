import ProtocolSimulation

namespace HalfDuplexReview

variable {X Y Z : Type}

private def constantAdvice (a b : Bool) : ℕ → Bool × Bool := fun _ => (a,b)

private def firstBit : HalfDuplexAction → Bool
  | .send b => b
  | .receive => false

private theorem sent_or_receives (a : HalfDuplexAction) :
    (∃ b, a=.send b) ∨ a=.receive := by
  cases a with
  | send b => exact Or.inl ⟨b,rfl⟩
  | receive => exact Or.inr rfl

theorem halfDuplex_zero_classical [Nonempty X] [Nonempty Y]
    {f : X → Y → Z} (hh : HalfDuplexComputes f 0) : ClassicalComputes f 0 := by
  obtain ⟨P,hP⟩ := hh
  exact ⟨.leaf (P.aliceOut []),le_rfl,
    fun x y => (hP x y (constantAdvice false false)).1⟩

theorem halfDuplex_one_classical {f : X → Y → Z}
    (hh : HalfDuplexComputes f 1) : ClassicalComputes f 1 := by
  classical
  obtain ⟨P,hP⟩ := hh
  have aliceSent {x : X} {a : Bool} (ha : P.aliceAct [] x=.send a) (y : Y) :
      P.aliceOut [.sent a]=f x y := by
    have h := (hP x y (constantAdvice false false)).1
    cases hy : P.bobAct [] y <;> simpa [halfDuplexRun,halfDuplexRound,ha,hy] using h
  have bobSent {y : Y} {b : Bool} (hy : P.bobAct [] y=.send b) (x : X) :
      P.bobOut [.sent b]=f x y := by
    have h := (hP x y (constantAdvice false false)).2
    cases ha : P.aliceAct [] x <;> simpa [halfDuplexRun,halfDuplexRound,ha,hy] using h
  by_cases ha : ∃ x, P.aliceAct [] x=.receive
  · by_cases hb : ∃ y, P.bobAct [] y=.receive
    · obtain ⟨x₀,hx₀⟩ := ha
      obtain ⟨y₀,hy₀⟩ := hb
      let z := f x₀ y₀
      have hA (a : Bool) : P.aliceOut [.received a]=z := by
        have h := (hP x₀ y₀ (constantAdvice a false)).1
        simpa [halfDuplexRun,halfDuplexRound,hx₀,hy₀,constantAdvice,z] using h
      have hB (b : Bool) : P.bobOut [.received b]=z := by
        have h := (hP x₀ y₀ (constantAdvice false b)).2
        simpa [halfDuplexRun,halfDuplexRound,hx₀,hy₀,constantAdvice,z] using h
      have hrow (x : X) : f x y₀=z := by
        have h := (hP x y₀ (constantAdvice false false)).2
        cases hx : P.aliceAct [] x <;>
          simpa [halfDuplexRun,halfDuplexRound,hx,hy₀,constantAdvice,hB] using h.symm
      refine ⟨.leaf z,by simp [ClassicalProtocol.depth],fun x y => ?_⟩
      change z=f x y
      rcases sent_or_receives (P.aliceAct [] x) with ⟨bit,hs⟩ | hr
      · exact (hrow x).symm.trans ((aliceSent hs y₀).symm.trans (aliceSent hs y))
      · have h := (hP x y (constantAdvice false false)).1
        cases hy : P.bobAct [] y <;>
          simpa [halfDuplexRun,halfDuplexRound,hr,hy,constantAdvice,hA] using h
    · refine ⟨.bob (fun y => firstBit (P.bobAct [] y))
        (fun b => .leaf (P.bobOut [.sent b])),by simp [ClassicalProtocol.depth],fun x y => ?_⟩
      rcases sent_or_receives (P.bobAct [] y) with ⟨b,hy⟩ | hy
      · simpa only [ClassicalProtocol.eval,hy,firstBit] using bobSent hy x
      · exact (hb ⟨y,hy⟩).elim
  · refine ⟨.alice (fun x => firstBit (P.aliceAct [] x))
      (fun a => .leaf (P.aliceOut [.sent a])),by simp [ClassicalProtocol.depth],fun x y => ?_⟩
    rcases sent_or_receives (P.aliceAct [] x) with ⟨a,hx⟩ | hx
    · simpa only [ClassicalProtocol.eval,hx,firstBit] using aliceSent hx y
    · exact (ha ⟨x,hx⟩).elim

private def lookupBob [DecidableEq Y] (f : X → Y → Z) (x : X) (fallback : Z) :
    List Y → ClassicalProtocol X Y Z
  | [] => .leaf fallback
  | y::ys => .bob (fun z => decide (z=y))
      (fun b => if b then .leaf (f x y) else lookupBob f x fallback ys)

private theorem lookupBob_correct [DecidableEq Y] (f : X → Y → Z) (x : X) (fallback : Z)
    (ys : List Y) (y : Y) (hy : y∈ys) : (lookupBob f x fallback ys).eval x y = f x y := by
  induction ys with
  | nil => simp at hy
  | cons z zs ih =>
    by_cases he : y=z
    · subst y
      simp [lookupBob,ClassicalProtocol.eval]
    · simpa [lookupBob,ClassicalProtocol.eval,he] using ih ((List.mem_cons.mp hy).resolve_left he)

private def lookupAlice [DecidableEq X] [DecidableEq Y] (f : X → Y → Z) (ys : List Y)
    (fallback : Z) : List X → ClassicalProtocol X Y Z
  | [] => .leaf fallback
  | x::xs => .alice (fun z => decide (z=x))
      (fun b => if b then lookupBob f x fallback ys else lookupAlice f ys fallback xs)

private theorem lookupAlice_correct [DecidableEq X] [DecidableEq Y] (f : X → Y → Z)
    (xs : List X) (ys : List Y) (fallback : Z) (x : X) (y : Y)
    (hx : x∈xs) (hy : y∈ys) : (lookupAlice f ys fallback xs).eval x y = f x y := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    by_cases he : x=z
    · subst x
      simpa [lookupAlice,ClassicalProtocol.eval] using lookupBob_correct f z fallback ys y hy
    · simpa [lookupAlice,ClassicalProtocol.eval,he] using ih ((List.mem_cons.mp hx).resolve_left he)

theorem classicalComputes_some [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Z) : Set.Nonempty {h | ClassicalComputes f h} := by
  classical
  let fallback := f (Classical.choice inferInstance) (Classical.choice inferInstance)
  let P := lookupAlice f (Finset.univ : Finset Y).toList fallback (Finset.univ : Finset X).toList
  exact ⟨P.depth,P,le_rfl,fun x y => lookupAlice_correct f _ _ _ x y (by simp) (by simp)⟩

theorem classicalComplexity_eq_halfDuplex_of_le_one [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Z) (h : halfDuplexComplexity f ≤ 1) :
    classicalComplexity f = halfDuplexComplexity f := by
  have hC := classicalComputes_some f
  have hH : Set.Nonempty {h | HalfDuplexComputes f h} :=
    ⟨classicalComplexity f, classical_translates_halfDuplex (Nat.sInf_mem hC)⟩
  apply le_antisymm _ (Nat.sInf_le (classical_translates_halfDuplex (Nat.sInf_mem hC)))
  have hh : HalfDuplexComputes f (halfDuplexComplexity f) := Nat.sInf_mem hH
  change classicalComplexity f ≤ halfDuplexComplexity f
  rcases (show halfDuplexComplexity f=0 ∨ halfDuplexComplexity f=1 by omega) with hz | ho
  · rw [hz] at hh ⊢
    exact Nat.sInf_le (halfDuplex_zero_classical hh)
  · rw [ho] at hh ⊢
    exact Nat.sInf_le (halfDuplex_one_classical hh)

end HalfDuplexReview
