import Mathlib

/-- An action of one player in one round of a half-duplex protocol: send a bit, or receive. -/
inductive HalfDuplexAction
  | send (b : Bool)
  | receive

/-- What a player records in one round: the bit it sent, or the bit it received. These are the
edge labels s0, s1, r0 and r1 of the protocol trees of Hoover, Impagliazzo, Mihajlin and Smal. -/
inductive HalfDuplexEvent
  | sent (b : Bool)
  | received (b : Bool)

/-- A half-duplex protocol with a fixed number of rounds, given by the strategies of Alice, who
holds `x : X`, and Bob, who holds `y : Y`. A player's action in a round depends on its own input
and on the list of its own earlier events, which is its position in its protocol tree. Its output
depends only on its final list of events, which is the leaf label of its protocol tree. -/
structure HalfDuplexProtocol (X Y Z : Type) where
  aliceAct : List HalfDuplexEvent → X → HalfDuplexAction
  bobAct : List HalfDuplexEvent → Y → HalfDuplexAction
  aliceOut : List HalfDuplexEvent → Z
  bobOut : List HalfDuplexEvent → Z

/-- The events of one round for Alice and for Bob, given their actions and the pair of bits that
the malicious adversary delivers to Alice and to Bob when the round is silent. If one player sends
and the other receives, the receiver records the bit sent. If both send, the round is spent and
each records only its own bit. If both receive, each records the bit the adversary gives it. -/
def halfDuplexRound : HalfDuplexAction → HalfDuplexAction → Bool × Bool →
    HalfDuplexEvent × HalfDuplexEvent
  | .send i, .receive, _ => (.sent i, .received i)
  | .receive, .send j, _ => (.received j, .sent j)
  | .send i, .send j, _ => (.sent i, .sent j)
  | .receive, .receive, (a, b) => (.received a, .received b)

/-- The event lists of Alice and of Bob after `t` rounds on inputs `x` and `y`, when the adversary
delivers the pair `adv k` in round `k` whenever that round is silent. -/
def halfDuplexRun {X Y Z : Type} (P : HalfDuplexProtocol X Y Z) (x : X) (y : Y)
    (adv : ℕ → Bool × Bool) : ℕ → List HalfDuplexEvent × List HalfDuplexEvent
  | 0 => ([], [])
  | t + 1 =>
    let views := halfDuplexRun P x y adv t
    let events := halfDuplexRound (P.aliceAct views.1 x) (P.bobAct views.2 y) (adv t)
    (views.1 ++ [events.1], views.2 ++ [events.2])

/-- `HalfDuplexComputes f h`: some half-duplex protocol with `h` rounds computes `f` against the
malicious adversary, so that for all inputs and all bits delivered in silent rounds both players
output `f x y` after round `h`. -/
def HalfDuplexComputes {X Y Z : Type} (f : X → Y → Z) (h : ℕ) : Prop :=
  ∃ P : HalfDuplexProtocol X Y Z, ∀ (x : X) (y : Y) (adv : ℕ → Bool × Bool),
    P.aliceOut (halfDuplexRun P x y adv h).1 = f x y ∧
      P.bobOut (halfDuplexRun P x y adv h).2 = f x y

/-- The adversarial half-duplex communication complexity of `f`: the least number of rounds of a
half-duplex protocol that computes `f` against the malicious adversary. -/
noncomputable def halfDuplexComplexity {X Y Z : Type} (f : X → Y → Z) : ℕ :=
  sInf {h | HalfDuplexComputes f h}

/-- A classical deterministic protocol tree in the model of Yao. A leaf carries an output. At an
inner node Alice or Bob sends one bit computed from her or his own input, and the protocol goes on
in the subtree for that bit. -/
inductive ClassicalProtocol (X Y Z : Type)
  | leaf (z : Z)
  | alice (send : X → Bool) (next : Bool → ClassicalProtocol X Y Z)
  | bob (send : Y → Bool) (next : Bool → ClassicalProtocol X Y Z)

/-- The depth of a classical protocol tree. -/
def ClassicalProtocol.depth {X Y Z : Type} : ClassicalProtocol X Y Z → ℕ
  | .leaf _ => 0
  | .alice _ next => max (next false).depth (next true).depth + 1
  | .bob _ next => max (next false).depth (next true).depth + 1

/-- The output of a classical protocol tree on inputs `x` and `y`. -/
def ClassicalProtocol.eval {X Y Z : Type} : ClassicalProtocol X Y Z → X → Y → Z
  | .leaf z, _, _ => z
  | .alice send next, x, y => (next (send x)).eval x y
  | .bob send next, x, y => (next (send y)).eval x y

/-- `ClassicalComputes f h`: some classical protocol tree of depth at most `h` computes `f`. -/
def ClassicalComputes {X Y Z : Type} (f : X → Y → Z) (h : ℕ) : Prop :=
  ∃ p : ClassicalProtocol X Y Z, p.depth ≤ h ∧ ∀ (x : X) (y : Y), p.eval x y = f x y

/-- The classical deterministic communication complexity of `f`: the least depth of a classical
protocol tree computing `f`. -/
noncomputable def classicalComplexity {X Y Z : Type} (f : X → Y → Z) : ℕ :=
  sInf {h | ClassicalComputes f h}

/-- Open problem 2 of Kuptsov, arXiv 2612.08850 version 1, Section 5: every total function on
finite nonempty sets whose adversarial half-duplex complexity is at most three has classical
deterministic communication complexity equal to its adversarial half-duplex complexity. -/
def wishpool_target_prop : Prop :=
  ∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (f : X → Y → Z), halfDuplexComplexity f ≤ 3 →
      classicalComplexity f = halfDuplexComplexity f
