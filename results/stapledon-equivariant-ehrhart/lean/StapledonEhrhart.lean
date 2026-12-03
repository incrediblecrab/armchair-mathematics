import StapledonEhrhart.Obstruction
import StapledonEhrhart.Statement
import StapledonEhrhart.Witness
import StapledonEhrhart.Geometry
import StapledonEhrhart.Counting
import StapledonEhrhart.Determinants
import StapledonEhrhart.ClassFunction
import StapledonEhrhart.Characters
import StapledonEhrhart.Series
import StapledonEhrhart.Main
import StapledonEhrhart.Audit

/-!
# Stapledon's Conjecture 12.2 (arXiv:1003.5875v3) is false

Root module. `StapledonEhrhart/Statement.lean` states the conjecture from Stapledon's definitions
(`Conjecture122`): equivariant Ehrhart series, φ[t] by Stapledon's relation, effectiveness, φ[1]
and permutation characters. `StapledonEhrhart/Main.lean` proves `not_conjecture122` with
G = S₃ × C₅ acting on a 14-dimensional join of two lattice polytopes: it computes the fixed
lattice points of every dilate for all m, the determinants det(I − tρ(g)), φ[t] as a polynomial,
its decomposition into irreducible characters with nonnegative multiplicities, and φ[1], which
`StapledonEhrhart/Obstruction.lean` shows is not a permutation character.
`StapledonEhrhart/Audit.lean` fails the build if a main theorem depends on `sorryAx` or on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
