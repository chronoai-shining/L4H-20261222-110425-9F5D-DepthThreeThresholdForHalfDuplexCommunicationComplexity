# Depth-three threshold for the equality of classical and adversarial half-duplex communication complexity

## Original statement

For all finite nonempty sets $X$, $Y$, $Z$ and every total function $f\colon X\times Y\to Z$ with $C_a^{\mathrm{hd}}(f)\le 3$, the classical deterministic communication complexity of $f$ equals its adversarial half-duplex communication complexity: $\mathrm{CC}(f)=C_a^{\mathrm{hd}}(f)$.

## Source or original work

Timur Kuptsov, arXiv 2612.08850 version 1, Section 5, open problem 2.

## Definitions and assumptions

Alice holds $x\in X$ and Bob holds $y\in Y$. In each round of a half-duplex protocol each player chooses, from its own input and its own earlier events, to send $0$, send $1$ or receive. If one player sends a bit and the other receives, the receiver gets that bit; if both send, both bits are lost; if both receive, a malicious adversary gives Alice an arbitrary bit and Bob an arbitrary, possibly different, bit. Each player's output depends only on its own sequence of events, the label of the leaf it reaches. $C_a^{\mathrm{hd}}(f)$ is the least $h$ such that some protocol of $h$ rounds makes both players output $f(x,y)$ for all inputs and all choices of the adversary. $\mathrm{CC}(f)$ is the least depth of a classical deterministic protocol tree in the model of Yao computing $f$, in which a designated player sends one bit at each inner node and each leaf carries an output.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 5, Open problems, item 2, depth-three threshold

https://arxiv.org/pdf/2612.08850v1

Paper 6b2a37e3c2d5ca259e1db573 / 3 / s5op2

SHA-256: f5abe6a7f237de16f1df5bfc4badacf8d86421d0bd55227115e94dce6d091fc5

Page 12, Section 5, Open problems, item 2, depth-three threshold

2. Depth-3 threshold. Does CC(f) = Cₐʰᵈ(f) hold for all total functions with Cₐʰᵈ(f) ≤ 3?
