import TwoRoundViews

namespace HalfDuplexReview

variable {X Y Z : Type}

def ConstantRow (f : X → Y → Z) (x : X) : Prop := ∀ y y', f x y=f x y'
def ConstantCol (f : X → Y → Z) (y : Y) : Prop := ∀ x x', f x y=f x' y

private theorem columns_vary_forces_rows_constant
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : TwoCorrect P f)
    {x₁ x₂ : X} {y₀ : Y} (hx₁ : P.aliceAct [] x₁=.receive)
    (hx₂ : P.aliceAct [] x₂=.receive) (hy₀ : P.bobAct [] y₀=.receive)
    (hd : f x₁ y₀≠f x₂ y₀) : ∀ x y, f x y=f x y₀ := by
  have hB (b : Bool) : P.bobAct [.received b] y₀=.receive := by
    cases he : P.bobAct [.received b] y₀ with
    | receive => rfl
    | send z =>
      have e₁ : P.bobOut [.received b,.sent z]=f x₁ y₀ := by
        simpa [initialB,nextB,hy₀,hx₁,localEvent,wire,he] using
          (h x₁ y₀ (false,b) (false,false)).2
      have e₂ : P.bobOut [.received b,.sent z]=f x₂ y₀ := by
        simpa [initialB,nextB,hy₀,hx₂,localEvent,wire,he] using
          (h x₂ y₀ (false,b) (false,false)).2
      exact (hd (e₁.symm.trans e₂)).elim
  have hdiff (b : Bool) :
      P.bobOut [.received b,.received false] ≠ P.bobOut [.received b,.received true] := by
    intro he
    have hh (x : X) (hx : P.aliceAct [] x=.receive) :
        P.bobOut [.received b,.received false]=f x y₀ := by
      have he' : P.bobOut [.received b,.received
          (wire (P.aliceAct [.received false] x) false)]=f x y₀ := by
        simpa [initialA,initialB,nextB,hy₀,hx,localEvent,wire,hB] using
          (h x y₀ (false,b) (false,false)).2
      cases hw : wire (P.aliceAct [.received false] x) false
      · simpa [hw] using he'
      · rw [hw,←he] at he'
        exact he'
    exact hd ((hh x₁ hx₁).symm.trans (hh x₂ hx₂))
  have hA (x : X) (u : Bool × Bool) :
      P.aliceAct [initialA P x y₀ u] x≠.receive := by
    intro ha
    let b := wire (P.aliceAct [] x) u.2
    have hi : initialB P x y₀ u=.received b := by simp [b,initialB,hy₀,localEvent]
    have e₀ : P.bobOut [.received b,.received false]=f x y₀ := by
      simpa [nextB,hi,hB,ha,localEvent,wire] using (h x y₀ u (false,false)).2
    have e₁ : P.bobOut [.received b,.received true]=f x y₀ := by
      simpa [nextB,hi,hB,ha,localEvent,wire] using (h x y₀ u (false,true)).2
    exact hdiff b (e₀.trans e₁.symm)
  intro x y
  cases hx : P.aliceAct [] x with
  | send a =>
    have hh : P.aliceAct [.sent a] x≠.receive := by
      simpa [initialA,hx,localEvent] using hA x (false,false)
    cases hs : P.aliceAct [.sent a] x with
    | receive => exact (hh hs).elim
    | send b => exact row_constant_of_two_sends h hx hs y y₀
  | receive =>
    let a := wire (P.bobAct [] y) false
    have hh : P.aliceAct [.received a] x≠.receive := by
      simpa [initialA,hx,hy₀,localEvent,wire] using hA x (a,false)
    cases hs : P.aliceAct [.received a] x with
    | receive => exact (hh hs).elim
    | send b =>
      have h₁ : initialA P x y (false,false)=.received a := by simp [a,initialA,hx,localEvent]
      have e₀ : P.aliceOut [.received a,.sent b]=f x y₀ := by
        simpa [initialA,nextA,hx,hy₀,localEvent,wire,hs] using (h x y₀ (a,false) (false,false)).1
      have e₁ : P.aliceOut [.received a,.sent b]=f x y := by
        simpa [h₁,nextA,hs,localEvent] using (h x y (false,false) (false,false)).1
      exact e₁.symm.trans e₀

private theorem nonconstant_col_on_receive_rows
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : TwoCorrect P f)
    {y₀ : Y} (hy₀ : P.bobAct [] y₀=.receive) {k : Z}
    (hRR : ∀ x y, P.aliceAct [] x=.receive → P.bobAct [] y=.receive → f x y=k)
    {x : X} {y : Y} (hx : P.aliceAct [] x=.receive) (hn : ¬ ConstantCol f y) :
    f x y=k := by
  cases hy : P.bobAct [] y with
  | receive => exact hRR x y hx hy
  | send b =>
    have hInit : initialA P x y (false,false)=.received b := by simp [initialA,hx,hy,localEvent,wire]
    have hInit₀ : initialA P x y₀ (b,false)=.received b := by simp [initialA,hx,hy₀,localEvent,wire]
    cases ha : P.aliceAct [.received b] x with
    | send a =>
      have e : P.aliceOut [.received b,.sent a]=f x y := by
        simpa [hInit,nextA,ha,localEvent] using (h x y (false,false) (false,false)).1
      have e₀ : P.aliceOut [.received b,.sent a]=f x y₀ := by
        simpa [hInit₀,nextA,ha,localEvent] using (h x y₀ (b,false) (false,false)).1
      exact e.symm.trans (e₀.trans (hRR x y₀ hx hy₀))
    | receive =>
      cases hb : P.bobAct [.sent b] y with
      | send c => exact (hn (col_constant_of_two_sends h hy hb)).elim
      | receive =>
        let e := wire (P.bobAct [initialB P x y₀ (b,false)] y₀) false
        have e₀ : P.aliceOut [.received b,.received e]=f x y₀ := by
          simpa [hInit₀,nextA,ha,localEvent,e] using (h x y₀ (b,false) (false,false)).1
        have hInitB : initialB P x y (false,false)=.sent b := by simp [initialB,hy,localEvent]
        have e₁ : P.aliceOut [.received b,.received e]=f x y := by
          simpa [hInit,hInitB,nextA,ha,hb,localEvent,wire] using (h x y (false,false) (e,false)).1
        exact e₁.symm.trans (e₀.trans (hRR x y₀ hx hy₀))

private theorem two_nonconstant_intersection
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : TwoCorrect P f)
    {x₀ : X} {y₀ : Y} (hx₀ : P.aliceAct [] x₀=.receive) (hy₀ : P.bobAct [] y₀=.receive) {k : Z}
    (hRR : ∀ x y, P.aliceAct [] x=.receive → P.bobAct [] y=.receive → f x y=k)
    {x : X} {y : Y} (hnx : ¬ ConstantRow f x) (hny : ¬ ConstantCol f y) : f x y=k := by
  cases hx : P.aliceAct [] x with
  | receive => exact nonconstant_col_on_receive_rows h hy₀ hRR hx hny
  | send a =>
    cases hy : P.bobAct [] y with
    | receive =>
      exact nonconstant_col_on_receive_rows h.flip hx₀ (fun y x hh hh' => hRR x y hh' hh) hy hnx
    | send b =>
      cases ha : P.aliceAct [.sent a] x with
      | send r => exact (hnx (row_constant_of_two_sends h hx ha)).elim
      | receive =>
        cases hb : P.bobAct [.sent b] y with
        | send r => exact (hny (col_constant_of_two_sends h hy hb)).elim
        | receive =>
          let e := wire (P.bobAct [initialB P x y₀ (false,false)] y₀) false
          have e₀ : P.aliceOut [.sent a,.received e]=f x y₀ := by
            simpa [initialA,nextA,hx,ha,localEvent,e] using (h x y₀ (false,false) (false,false)).1
          have hInitB : initialB P x y (false,false)=.sent b := by simp [initialB,hy,localEvent]
          have e₁ : P.aliceOut [.sent a,.received e]=f x y := by
            simpa [nextA,initialA,hx,localEvent,ha,hInitB,hb,wire] using
              (h x y (false,false) (e,false)).1
          exact e₁.symm.trans (e₀.trans
            (nonconstant_col_on_receive_rows h.flip hx₀ (fun y x hh hh' => hRR x y hh' hh) hy₀ hnx))

theorem classical_two_when_both_can_receive {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : TwoCorrect P f) {x₀ : X} {y₀ : Y}
    (hx₀ : P.aliceAct [] x₀=.receive) (hy₀ : P.bobAct [] y₀=.receive) :
    ClassicalComputes f 2 := by
  classical
  by_cases hX : ∃ x₁ x₂ y, P.aliceAct [] x₁=.receive ∧ P.aliceAct [] x₂=.receive ∧
      P.bobAct [] y=.receive ∧ f x₁ y≠f x₂ y
  · obtain ⟨x₁,x₂,y,hx₁,hx₂,hy,hd⟩ := hX
    exact classical_two_from_row_constancy h y (columns_vary_forces_rows_constant h hx₁ hx₂ hy hd)
  by_cases hY : ∃ x y₁ y₂, P.aliceAct [] x=.receive ∧ P.bobAct [] y₁=.receive ∧
      P.bobAct [] y₂=.receive ∧ f x y₁≠f x y₂
  · obtain ⟨x,y₁,y₂,hx,hy₁,hy₂,hd⟩ := hY
    exact classical_two_from_col_constancy h x (fun x' y =>
      columns_vary_forces_rows_constant h.flip hy₁ hy₂ hx hd y x')
  let k := f x₀ y₀
  have hRR (x y) (hx : P.aliceAct [] x=.receive) (hy : P.bobAct [] y=.receive) : f x y=k := by
    have h₁ : f x y=f x₀ y := of_not_not (fun hne => hX ⟨x,x₀,y,hx,hx₀,hy,hne⟩)
    have h₂ : f x₀ y=f x₀ y₀ := of_not_not (fun hne => hY ⟨x₀,y,y₀,hx₀,hy,hy₀,hne⟩)
    exact h₁.trans h₂
  have hNC (x y) (hx : ¬ ConstantRow f x) (hy : ¬ ConstantCol f y) : f x y=k :=
    two_nonconstant_intersection h hx₀ hy₀ hRR hx hy
  by_cases hrows : ∃ x, ConstantRow f x
  · by_cases hcols : ∃ y, ConstantCol f y
    · obtain ⟨x',hx'⟩ := hrows
      obtain ⟨y',hy'⟩ := hcols
      let z := f x' y'
      refine ⟨.alice (fun x => decide (ConstantRow f x)) (fun a => if a then .leaf z else
        .bob (fun y => decide (ConstantCol f y)) (fun b => .leaf (if b then z else k))),
        by simp [ClassicalProtocol.depth],fun x y => ?_⟩
      by_cases hx : ConstantRow f x
      · have he : f x y=z := (hx y y').trans (hy' x x')
        simp [ClassicalProtocol.eval,hx,he]
      · by_cases hy : ConstantCol f y
        · have he : f x y=z := (hy x x').trans (hx' y y')
          simp [ClassicalProtocol.eval,hx,hy,he]
        · simp [ClassicalProtocol.eval,hx,hy,hNC x y hx hy]
    · exact classical_two_from_row_constancy h y₀ (fun x y =>
        if hx : ConstantRow f x then hx y y₀ else
          (hNC x y hx (fun hy => hcols ⟨y,hy⟩)).trans
            (hNC x y₀ hx (fun hy => hcols ⟨y₀,hy⟩)).symm)
  · exact classical_two_from_col_constancy h x₀ (fun x y =>
      if hy : ConstantCol f y then hy x x₀ else
        (hNC x y (fun hx => hrows ⟨x,hx⟩) hy).trans
          (hNC x₀ y (fun hx => hrows ⟨x₀,hx⟩) hy).symm)

end HalfDuplexReview
