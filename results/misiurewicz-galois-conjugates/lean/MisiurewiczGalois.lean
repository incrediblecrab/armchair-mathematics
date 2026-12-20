import MisiurewiczGalois.Defs
import MisiurewiczGalois.Case54
import MisiurewiczGalois.Uniform
import MisiurewiczGalois.Main
import MisiurewiczGalois.Audit

/-!
# Galois conjugates of Misiurewicz points of unicritical correspondences (arXiv:2612.19584v1, Question 1.1)

Root module. `MisiurewiczGalois/Defs.lean` defines the correspondence `(w - c)^q = z^p`, forward orbits of the critical point, boundedness and Definition 1.2 (`Misiurewicz.IsMisiurewicz`) of G. Morales and C. Siqueira, arXiv:2612.19584v1.

`MisiurewiczGalois/Case54.lean` proves that at `(p, q) = (5, 4)` the tip `(ζ^3 - 1)^4`, `ζ = exp(2πi/5)`, is a Misiurewicz point and its Galois conjugate `(ζ - 1)^4` is not (`Misiurewicz.Case54.explicit_counterexample`). `MisiurewiczGalois/Uniform.lean` proves the same at `(p, p - 1)` for every odd `p ≥ 7`, with `(ζ_p^((p+1)/2) - 1)^(p-1)` and `(ζ_p - 1)^(p-1)` (`Misiurewicz.Uniform.uniform_counterexample`). `MisiurewiczGalois/Main.lean` states the negative answer to the first sentence of Question 1.1 (`Misiurewicz.question_1_1_negative`, `Misiurewicz.question_1_1_fails`).

`MisiurewiczGalois/Audit.lean` fails the build if a main theorem depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
