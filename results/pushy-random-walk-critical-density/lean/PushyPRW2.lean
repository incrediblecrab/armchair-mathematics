import PushyPRW2.Main
import PushyPRW2.Audit

/-!
# Uniqueness of the critical density of the pushy random walk PRW2 (arXiv:2611.27386v2)

Root module. `PushyPRW2/Main.lean` defines the mean offspring matrix `M` of the second-order
pushy random walk on the Bethe lattice from the closed forms (C1)–(C3) of J. Klinger,
arXiv:2611.27386v2, Appendix C, and proves `PRW2.unique_critical`: for `n = z - 1 ≥ 2`,
`0 < ρ < 1` and any pushing probabilities `π_f, π_d ∈ [0, 1]`, `M` has eigenvalue 1 if and only if
`ρ = 1 - 1/n³`. The key step is `PRW2.det_formula`, a closed factorization of `det (M - 1)`.

`PushyPRW2/Audit.lean` fails the build if a main theorem depends on `sorryAx` or on an axiom
other than `propext`, `Classical.choice` and `Quot.sound`.
-/
