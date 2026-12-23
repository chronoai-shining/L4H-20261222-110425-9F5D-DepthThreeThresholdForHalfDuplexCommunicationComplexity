import TwoRoundViews

namespace HalfDuplexReview

variable {X Y Z : Type}

theorem classical_of_local_one_round [Nonempty Z]
    (a : X → HalfDuplexAction) (b : Y → HalfDuplexAction)
    (A : X → HalfDuplexEvent → Z) (B : Y → HalfDuplexEvent → Z)
    (f : X → Y → Z)
    (h : ∀ x y u v,
      A x (localEvent (a x) (wire (b y) u)) = f x y ∧
      B y (localEvent (b y) (wire (a x) v)) = f x y) :
    ClassicalComputes f 1 := by
  classical
  have sentA {x : X} {i : Bool} (hx : a x=.send i) (y : Y) :
      A x (.sent i)=f x y := by
    simpa [hx,localEvent] using (h x y false false).1
  have sentB {y : Y} {i : Bool} (hy : b y=.send i) (x : X) :
      B y (.sent i)=f x y := by
    simpa [hy,localEvent] using (h x y false false).2
  have haAlways (ha : ¬ ∃ x, a x=.receive) (x : X) : a x=.send (wire (a x) false) := by
    cases he : a x with
    | send i => rfl
    | receive => exact (ha ⟨x,he⟩).elim
  have hbAlways (hb : ¬ ∃ y, b y=.receive) (y : Y) : b y=.send (wire (b y) false) := by
    cases he : b y with
    | send i => rfl
    | receive => exact (hb ⟨y,he⟩).elim
  by_cases ha : ∃ x, a x=.receive
  · obtain ⟨x₀,hx₀⟩ := ha
    by_cases hb : ∃ y, b y=.receive
    · obtain ⟨y₀,hy₀⟩ := hb
      let z := f x₀ y₀
      have hr (x : X) (hx : a x=.receive) (i : Bool) : A x (.received i)=z := by
        have e : A x (.received i)=f x y₀ := by
          simpa [hx,hy₀,localEvent,wire] using (h x y₀ i false).1
        have e₁ : B y₀ (.received false)=f x y₀ := by
          simpa [hx,hy₀,localEvent,wire] using (h x y₀ false false).2
        have e₂ : B y₀ (.received false)=z := by
          simpa [hx₀,hy₀,localEvent,wire,z] using (h x₀ y₀ false false).2
        exact e.trans (e₁.symm.trans e₂)
      have hc (y : Y) (hy : b y=.receive) (i : Bool) : B y (.received i)=z := by
        have e : B y (.received i)=f x₀ y := by
          simpa [hx₀,hy,localEvent,wire] using (h x₀ y false i).2
        have e₁ : A x₀ (.received false)=f x₀ y := by
          simpa [hx₀,hy,localEvent,wire] using (h x₀ y false false).1
        exact e.trans (e₁.symm.trans (hr x₀ hx₀ false))
      refine ⟨.leaf z,by simp [ClassicalProtocol.depth],fun x y => ?_⟩
      change z=f x y
      cases hx : a x with
      | receive =>
        have he := (h x y false false).1
        rw [hx] at he
        exact (hr x hx (wire (b y) false)).symm.trans he
      | send i =>
        have he := (h x y₀ false false).2
        rw [hy₀] at he
        exact ((hc y₀ hy₀ (wire (a x) false)).symm.trans he).trans
          ((sentA hx y₀).symm.trans (sentA hx y))
    · refine ⟨.bob (fun y => wire (b y) false) (fun i => .leaf (A x₀ (.received i))),
        by simp [ClassicalProtocol.depth],fun x y => ?_⟩
      change A x₀ (.received (wire (b y) false))=f x y
      have hx : A x₀ (.received (wire (b y) false))=f x₀ y := by
        simpa [hx₀,localEvent] using (h x₀ y false false).1
      exact hx.trans ((sentB (hbAlways hb y) x₀).symm.trans (sentB (hbAlways hb y) x))
  · by_cases hb : ∃ y, b y=.receive
    · obtain ⟨y₀,hy₀⟩ := hb
      refine ⟨.alice (fun x => wire (a x) false) (fun i => .leaf (B y₀ (.received i))),
        by simp [ClassicalProtocol.depth],fun x y => ?_⟩
      change B y₀ (.received (wire (a x) false))=f x y
      have hy : B y₀ (.received (wire (a x) false))=f x y₀ := by
        simpa [hy₀,localEvent] using (h x y₀ false false).2
      exact hy.trans ((sentA (haAlways ha x) y₀).symm.trans (sentA (haAlways ha x) y))
    · by_cases hxy : ∃ x : X, ∃ y : Y, True
      · obtain ⟨x₀,y₀,_⟩ := hxy
        refine ⟨.leaf (f x₀ y₀),by simp [ClassicalProtocol.depth],fun x y => ?_⟩
        change f x₀ y₀=f x y
        exact ((sentB (hbAlways hb y₀) x₀).symm.trans (sentB (hbAlways hb y₀) x)).trans
          ((sentA (haAlways ha x) y₀).symm.trans (sentA (haAlways ha x) y))
      · exact ⟨.leaf (Classical.choice inferInstance),by simp [ClassicalProtocol.depth],
          fun x y => (hxy ⟨x,y,trivial⟩).elim⟩

end HalfDuplexReview
