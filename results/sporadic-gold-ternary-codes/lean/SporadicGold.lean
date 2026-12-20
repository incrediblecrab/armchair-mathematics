import SporadicGold.Main
import SporadicGold.Audit

/-!
# The sporadic and Gold [243, 12, 144] ternary codes of arXiv:2612.21407 are not equivalent

Root module. `SporadicGold/Main.lean` builds the field K = F_3[X]/(X^6 + X + 2), the sporadic planar function
F1(x) = ρx^30 + x^10 + x^2 (ρ = α^91) and the Gold function x^10, the one-layer codes C_{F,1} of H. Liu, K. Pu and
Q. Liao, arXiv:2612.21407v1, Definition 3 and Example 20, as spans of 12 generator rows computed from the field model,
and proves `SporadicGold.sporadic_gold_not_monomially_equivalent` (no permutation of the 243 coordinates composed with
nonzero scalars maps one code onto the other, in either direction) and its special case
`SporadicGold.sporadic_gold_not_permutation_equivalent`. The invariant is the dimension of the Schur square
(`SporadicGold.schurSq_bounds`, `SporadicGold.finrank_schurSq_map`).

`SporadicGold/Audit.lean` fails the build if a main theorem depends on `sorryAx` or on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.
-/
