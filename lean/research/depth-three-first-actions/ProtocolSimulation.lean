import Target

namespace HalfDuplexReview

variable {X Y Z : Type}

def bit : HalfDuplexEvent → Bool
  | .sent b => b
  | .received b => b

def step : ClassicalProtocol X Y Z → Bool → ClassicalProtocol X Y Z
  | .leaf z, _ => .leaf z
  | .alice _ next, b => next b
  | .bob _ next, b => next b

def read (P : ClassicalProtocol X Y Z) (events : List HalfDuplexEvent) :
    ClassicalProtocol X Y Z := events.foldl (fun S e => step S (bit e)) P

def value : ClassicalProtocol X Y Z → Z
  | .leaf z => z
  | .alice _ next => value (next false)
  | .bob _ next => value (next false)

def sendChoiceA (P : ClassicalProtocol X Y Z) (x : X) : HalfDuplexAction :=
  match P with
  | .leaf _ => .send false
  | .alice send _ => .send (send x)
  | .bob _ _ => .receive

def sendChoiceB (P : ClassicalProtocol X Y Z) (y : Y) : HalfDuplexAction :=
  match P with
  | .leaf _ => .receive
  | .alice _ _ => .receive
  | .bob send _ => .send (send y)

def simulate (P : ClassicalProtocol X Y Z) : HalfDuplexProtocol X Y Z where
  aliceAct events x := sendChoiceA (read P events) x
  bobAct events y := sendChoiceB (read P events) y
  aliceOut events := value (read P events)
  bobOut events := value (read P events)

private theorem simulate_aliceAct (P : ClassicalProtocol X Y Z) (events) (x : X) :
    (simulate P).aliceAct events x = sendChoiceA (read P events) x := rfl

private theorem simulate_bobAct (P : ClassicalProtocol X Y Z) (events) (y : Y) :
    (simulate P).bobAct events y = sendChoiceB (read P events) y := rfl

def sendBit (P : ClassicalProtocol X Y Z) (x : X) (y : Y) : Bool :=
  match P with
  | .leaf _ => false
  | .alice send _ => send x
  | .bob send _ => send y

def progressed (x : X) (y : Y) (P : ClassicalProtocol X Y Z) : ℕ → ClassicalProtocol X Y Z
  | 0 => P
  | k+1 => step (progressed x y P k) (sendBit (progressed x y P k) x y)

private theorem read_append (P : ClassicalProtocol X Y Z) (events : List HalfDuplexEvent)
    (e : HalfDuplexEvent) : read P (events++[e]) = step (read P events) (bit e) := by
  simp [read,List.foldl_append]

theorem simulated_views (P : ClassicalProtocol X Y Z) (x : X) (y : Y)
    (adv : ℕ → Bool × Bool) (k : ℕ) :
    read P (halfDuplexRun (simulate P) x y adv k).1 = progressed x y P k ∧
    read P (halfDuplexRun (simulate P) x y adv k).2 = progressed x y P k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    simp only [halfDuplexRun,read_append,simulate_aliceAct,simulate_bobAct,ih.1,ih.2,progressed]
    cases progressed x y P k <;> simp [halfDuplexRound,bit,sendBit,step,sendChoiceA,sendChoiceB]

private theorem progressed_value (P : ClassicalProtocol X Y Z) (x : X) (y : Y)
    (k : ℕ) (hk : P.depth ≤ k) : value (progressed x y P k) = P.eval x y := by
  induction k generalizing P with
  | zero =>
    cases P <;> simp_all [ClassicalProtocol.depth,value,progressed,ClassicalProtocol.eval]
  | succ k ih =>
    have hshift (P' : ClassicalProtocol X Y Z) (i : ℕ) :
        progressed x y P' (i+1) = progressed x y (step P' (sendBit P' x y)) i := by
      induction i with
      | zero => rfl
      | succ i hi =>
        change step (progressed x y P' (i+1)) (sendBit (progressed x y P' (i+1)) x y) =
          step (progressed x y (step P' (sendBit P' x y)) i)
            (sendBit (progressed x y (step P' (sendBit P' x y)) i) x y)
        rw [hi]
    rw [hshift]
    cases P with
    | leaf z =>
      simpa only [step,ClassicalProtocol.eval,value] using
        ih (.leaf z) (by simp [ClassicalProtocol.depth])
    | alice send next =>
      have hmax : max (next false).depth (next true).depth ≤ k := by
        simpa [ClassicalProtocol.depth] using hk
      have hh : (next (send x)).depth ≤ k := by
        cases send x
        · exact (le_max_left _ _).trans hmax
        · exact (le_max_right _ _).trans hmax
      exact ih (next (send x)) hh
    | bob send next =>
      have hmax : max (next false).depth (next true).depth ≤ k := by
        simpa [ClassicalProtocol.depth] using hk
      have hh : (next (send y)).depth ≤ k := by
        cases send y
        · exact (le_max_left _ _).trans hmax
        · exact (le_max_right _ _).trans hmax
      exact ih (next (send y)) hh

theorem classical_translates_halfDuplex {f : X → Y → Z} {h : ℕ}
    (hc : ClassicalComputes f h) : HalfDuplexComputes f h := by
  obtain ⟨P,hP,hf⟩ := hc
  refine ⟨simulate P,fun x y adv => ?_⟩
  have hs := simulated_views P x y adv h
  have hv := (progressed_value P x y h hP).trans (hf x y)
  constructor
  · change value (read P (halfDuplexRun (simulate P) x y adv h).1) = f x y
    exact (congrArg value hs.1).trans hv
  · change value (read P (halfDuplexRun (simulate P) x y adv h).2) = f x y
    exact (congrArg value hs.2).trans hv

end HalfDuplexReview
