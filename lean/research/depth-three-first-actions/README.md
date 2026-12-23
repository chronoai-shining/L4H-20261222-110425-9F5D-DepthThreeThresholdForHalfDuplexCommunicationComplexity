# The depth-two case and a reduction at depth three

Lean proves equality of the classical and adversarial half-duplex complexities whenever the adversarial half-duplex complexity is at most two. It also proves that any correct three-round protocol whose function requires more than three classical bits must realize all three first-round actions on each side. The unrestricted depth-three case of Kuptsov's Open Problem 2 remains open. [Fixed edition, Section 5](https://arxiv.org/pdf/2612.08850v1#page=12)

The key declarations are `HalfDuplexReview.classicalComplexity_eq_halfDuplex_of_le_two` in [TwoRoundThreshold.lean](TwoRoundThreshold.lean) and `HalfDuplexReview.full_first_actions_of_depth_three_gap` in [ThreeRoundFirstActions.lean](ThreeRoundFirstActions.lean).

The depth-two proof splits on whether each player can receive initially. When one player always sends, a classical bit selects a one-round suffix. When both can receive, the proof uses the submatrix of pairs of receiving inputs. Variation along an axis there forces the output to depend only on the input on that axis. If that submatrix is constant, every intersection of a nonconstant row and a nonconstant column has its value. The constant rows and columns then give a classical protocol of depth at most two.

At depth three, a player who always sends can send that bit classically. If Bob can send only one bit value, say `q`, give Alice `q` whenever the first round is silent. Alice can then reconstruct her first local event from her input. Alice sends Bob her first bit, using a fixed default when she receives, and Bob can reconstruct his first local event from his input and the classical bit. Each branch has a local two-round half-duplex suffix. `HalfDuplexReview.global_of_local` makes its leaf outputs constant by splicing executions with the same local history, formalizing the local-to-global step cited in Section 2.2 of the source.

## Replay in the topic environment

Run this from the repository root after preparing the pinned dependencies in `lean/environment`. It uses Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
set -e
scratch=$(mktemp -d)
cp lean/targets/proposition/Target.lean "$scratch/"
cp lean/research/depth-three-first-actions/*.lean "$scratch/"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$scratch:$(cd lean/environment && lake env printenv LEAN_PATH)"
cd "$scratch"
for module in Target ProtocolSimulation OneRound TwoRoundViews OneRoundLocal \
  TwoRoundMixed TwoRoundThreshold LocalOutputs ThreeRoundFirstActions; do
  lean -o "$module.olean" "$module.lean"
done
lean Audit.lean
```

The audit reports only `propext`, `Classical.choice` and `Quot.sound` for the checked declarations.
