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
import StapledonEhrhart.Statement124
import StapledonEhrhart.FreeSum
import StapledonEhrhart.FreeSumCount
import StapledonEhrhart.Main124
import StapledonEhrhart.Statement15
import StapledonEhrhart.Main15
import StapledonEhrhart.Audit

/-!
# Stapledon's Conjectures 12.2 and 12.4 (arXiv:1003.5875v3) are false

Root module. `StapledonEhrhart/Statement.lean` states Conjecture 12.2 from Stapledon's definitions
(`Conjecture122`): equivariant Ehrhart series, φ[t] by Stapledon's relation, effectiveness, φ[1]
and permutation characters. `StapledonEhrhart/Main.lean` proves `not_conjecture122` with
G = S₃ × C₅ acting on a 14-dimensional join of two lattice polytopes: it computes the fixed
lattice points of every dilate for all m, the determinants det(I − tρ(g)), φ[t] as a polynomial,
its decomposition into irreducible characters with nonnegative multiplicities, and φ[1], which
`StapledonEhrhart/Obstruction.lean` shows is not a permutation character.

`StapledonEhrhart/Statement124.lean` states Conjecture 12.4 and its special case with a G-fixed
interior lattice point (`Conjecture124Fixed`), on the same definitions. `StapledonEhrhart/Main124.lean`
proves `not_conjecture124Fixed` with G = C₂ acting on a 17-dimensional free sum of a cube
(Stapledon's Example 7.6) and a simplex: `FreeSum.lean` checks the hypotheses and describes the
lattice points of every dilate, `FreeSumCount.lean` counts them for all m, and `Main124.lean`
reads off φ₁₀ = 14 · sign, whose trivial multiplicity is 0 while h*₁₀ = 14.

`StapledonEhrhart/Statement15.lean` states Clarke and Kölbl's Conjecture 1.5 (arXiv:2412.06524v2),
which assumes H*[t] an effective polynomial, in the same fixed-interior-point case
(`Conjecture15Fixed`). `StapledonEhrhart/Main15.lean` proves `not_conjecture15Fixed` with the same
free sum for the weights (1⁸, 4³, 6³, 10, 13), of dimension 19: every H*_m is a non-negative
combination of the trivial and sign characters, and H*₁₀ = 44 · sign while h*₁₀ = 44.

`StapledonEhrhart/Audit.lean` fails the build if a main theorem depends on `sorryAx` or on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
