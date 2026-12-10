import MattheusDirections.Main
import MattheusDirections.Audit

/-!
# Mattheus's conjecture: `p` points of `F_p³` not in a plane determine at least `p + 2` directions

Root module. `MattheusDirections/Main.lean` proves, for every prime `p` and every set `A` of `p`
points of `F_p³ = Fin 3 → ZMod p` such that no affine plane `a + W` (`W` a two-dimensional
subspace) contains `A`,

  p + 2 ≤ #{ span {y − x} : x, y ∈ A, x ≠ y }   (`directions_ge_p_add_two`),

the number of directions determined by `A`, counted with `Set.ncard`, and the bound `p + 1` of
Mattheus's Conjecture 6.2.7 (`mattheus_conjecture`). That `p + 2` is attained for `p ≡ 1 (mod 3)`
is not proved here.

`MattheusDirections/Audit.lean` fails the build if a listed theorem depends on `sorryAx` or on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
