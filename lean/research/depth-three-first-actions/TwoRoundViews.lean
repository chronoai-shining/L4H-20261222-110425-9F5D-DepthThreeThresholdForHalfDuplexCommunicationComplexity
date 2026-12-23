import ProtocolSimulation

namespace HalfDuplexReview

variable {X Y Z : Type}

def localEvent (a : HalfDuplexAction) (input : Bool) : HalfDuplexEvent :=
  match a with
  | .send b => .sent b
  | .receive => .received input

def wire (a : HalfDuplexAction) (defaultBit : Bool) : Bool :=
  match a with
  | .send b => b
  | .receive => defaultBit

theorem localEvent_bit (a : HalfDuplexAction) (input : Bool) :
    localEvent a (bit (localEvent a input))=localEvent a input := by
  cases a <;> rfl

theorem round_local (a b : HalfDuplexAction) (u : Bool × Bool) :
    halfDuplexRound a b u = (localEvent a (wire b u.1),localEvent b (wire a u.2)) := by
  cases a <;> cases b <;> cases u <;> rfl

def initialA (P : HalfDuplexProtocol X Y Z) (x : X) (y : Y) (u : Bool × Bool) :
    HalfDuplexEvent :=
  localEvent (P.aliceAct [] x) (wire (P.bobAct [] y) u.1)

def initialB (P : HalfDuplexProtocol X Y Z) (x : X) (y : Y) (u : Bool × Bool) :
    HalfDuplexEvent :=
  localEvent (P.bobAct [] y) (wire (P.aliceAct [] x) u.2)

def nextA (P : HalfDuplexProtocol X Y Z) (x : X) (y : Y) (u v : Bool × Bool) :
    HalfDuplexEvent :=
  localEvent (P.aliceAct [initialA P x y u] x)
    (wire (P.bobAct [initialB P x y u] y) v.1)

def nextB (P : HalfDuplexProtocol X Y Z) (x : X) (y : Y) (u v : Bool × Bool) :
    HalfDuplexEvent :=
  localEvent (P.bobAct [initialB P x y u] y)
    (wire (P.aliceAct [initialA P x y u] x) v.2)

def TwoCorrect (P : HalfDuplexProtocol X Y Z) (f : X → Y → Z) : Prop :=
  ∀ x y u v,
    P.aliceOut [initialA P x y u, nextA P x y u v]=f x y ∧
    P.bobOut [initialB P x y u, nextB P x y u v]=f x y

theorem twoCorrect_of_runs {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (hc : ∀ x y adv, P.aliceOut (halfDuplexRun P x y adv 2).1 = f x y ∧
      P.bobOut (halfDuplexRun P x y adv 2).2 = f x y) : TwoCorrect P f := by
  intro x y u v
  have h := hc x y (fun k => if k=0 then u else v)
  simpa [halfDuplexRun,round_local,initialA,initialB,nextA,nextB] using h

def flip (P : HalfDuplexProtocol X Y Z) : HalfDuplexProtocol Y X Z where
  aliceAct := P.bobAct
  bobAct := P.aliceAct
  aliceOut := P.bobOut
  bobOut := P.aliceOut

theorem TwoCorrect.flip {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : TwoCorrect P f) : TwoCorrect (flip P) (fun y x => f x y) := by
  intro y x u v
  simpa [HalfDuplexReview.flip,initialA,initialB,nextA,nextB] using
    And.comm.mp (h x y (u.2,u.1) (v.2,v.1))

theorem row_constant_of_two_sends {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : TwoCorrect P f) {x : X} {a b : Bool}
    (ha : P.aliceAct [] x=.send a) (hb : P.aliceAct [.sent a] x=.send b) :
    ∀ y z, f x y=f x z := by
  have hh (y : Y) : P.aliceOut [.sent a,.sent b]=f x y := by
    simpa [initialA,nextA,ha,hb,localEvent] using (h x y (false,false) (false,false)).1
  exact fun y z => (hh y).symm.trans (hh z)

theorem col_constant_of_two_sends {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : TwoCorrect P f) {y : Y} {a b : Bool}
    (ha : P.bobAct [] y=.send a) (hb : P.bobAct [.sent a] y=.send b) :
    ∀ x z, f x y=f z y := row_constant_of_two_sends h.flip ha hb

theorem classical_two_from_row_constancy {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : TwoCorrect P f) (y₀ : Y) (hy : ∀ x y, f x y=f x y₀) : ClassicalComputes f 2 := by
  let e₁ (x : X) := initialB P x y₀ (false,false)
  let e₂ (x : X) := nextB P x y₀ (false,false) (false,false)
  let replay (a b : Bool) := let u := localEvent (P.bobAct [] y₀) a
    P.bobOut [u,localEvent (P.bobAct [u] y₀) b]
  refine ⟨.alice (fun x => bit (e₁ x)) (fun a =>
      .alice (fun x => bit (e₂ x)) (fun b => .leaf (replay a b))),
    by simp [ClassicalProtocol.depth],fun x y => ?_⟩
  have h₁ : localEvent (P.bobAct [] y₀) (bit (e₁ x))=e₁ x := localEvent_bit _ _
  have h₂ : localEvent (P.bobAct [e₁ x] y₀) (bit (e₂ x))=e₂ x := localEvent_bit _ _
  change replay (bit (e₁ x)) (bit (e₂ x))=f x y
  dsimp only [replay]
  rw [h₁,h₂,hy]
  exact (h x y₀ (false,false) (false,false)).2

theorem classical_two_from_col_constancy {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : TwoCorrect P f) (x₀ : X) (hx : ∀ x y, f x y=f x₀ y) : ClassicalComputes f 2 := by
  let e₁ (y : Y) := initialA P x₀ y (false,false)
  let e₂ (y : Y) := nextA P x₀ y (false,false) (false,false)
  let replay (a b : Bool) := let u := localEvent (P.aliceAct [] x₀) a
    P.aliceOut [u,localEvent (P.aliceAct [u] x₀) b]
  refine ⟨.bob (fun y => bit (e₁ y)) (fun a =>
      .bob (fun y => bit (e₂ y)) (fun b => .leaf (replay a b))),
    by simp [ClassicalProtocol.depth],fun x y => ?_⟩
  have h₁ : localEvent (P.aliceAct [] x₀) (bit (e₁ y))=e₁ y := localEvent_bit _ _
  have h₂ : localEvent (P.aliceAct [e₁ y] x₀) (bit (e₂ y))=e₂ y := localEvent_bit _ _
  change replay (bit (e₁ y)) (bit (e₂ y))=f x y
  dsimp only [replay]
  rw [h₁,h₂,hx]
  exact (h x₀ y (false,false) (false,false)).1

end HalfDuplexReview
