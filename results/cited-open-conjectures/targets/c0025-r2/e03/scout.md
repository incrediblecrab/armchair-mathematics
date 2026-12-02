**The five affine actions do not give a counterexample.** The smallest derangement proportion among them is
\[
\delta\!\left(A_{16}/\operatorname{AGL}_4(2)\right)
=\frac{7\,380\,358\,240\,540}{10\,461\,394\,944\,000}
>\frac{89}{325}.
\]
Here the notation denotes the coset action, not the action on the 16 vectors. I have no exact derangement count for the Conway or orthogonal actions, so I cannot conclude that Question 2.24 is either false or true.

**Affine structures.** A directly relevant source is Harald Fripertinger, *Cycle indices of linear, affine and projective groups* (1997). What matters here is the **support** of the affine cycle index, not its coefficients: an \(A_n\)-class meeting the stabilizer counts once, however many stabilizer elements it contains.

The following is reproducible arithmetic for the affine comparison. Write \(z_\lambda=\prod_i i^{m_i}m_i!\), where \(m_i\) is the multiplicity of \(i\) in \(\lambda\).
```text
T = empty set
for each invertible rational canonical form A of dimension d over F_p:
    for each b in F_p^d:
        λ = cycle type of x ↦ Ax+b
        if n - number_of_parts(λ) is even: insert λ into T
δ = 1 - sum(2/z_λ for λ in T)
if n = 32: add 1/z_(1,3,7,21) to δ
```
This gives \(13/45\) at \(n=8\) and \(22219/30240\) at \(n=9\). The split-class accounting behind the algorithm is:

| \(n\) | Split types met by the affine stabilizer |
|---|---|
| 8 | \((1,7)\), both halves |
| 9, 25, 27 | None |
| 16 | \((1,15)\), both halves |
| 32 | \((1,31)\), both halves; \((1,3,7,21)\), one half |

All unlisted split types miss in both halves. To identify the exceptional missed half, fix coordinates \(\mathbb F_4\oplus\mathbb F_8\). The **met** half contains multiplication by a pair of primitive elements, one in each field; the **missed** half is its conjugate by a transposition. Changing either primitive element gives an even conjugator on the product, since a coordinate permutation is repeated eight or four times. Changes of linear basis are even as well. In contrast, inversion on a single 7-, 15-, or 31-cycle is an odd conjugator, so the generator and its inverse witness both halves in those cases.

**Conway frames.** Conway and Sloane’s *Sphere Packings, Lattices and Groups* is the source I would use for the geometry of \(\Lambda/2\Lambda\); the *ATLAS of Finite Groups* is the class-data starting point. The shortest certificate needs only the actual embedding fusion \(f\) for \(2^{11}\!:\!M_{24}<Co_1\). If \(c_i\) is the ambient centralizer order, then
\[
\delta=\sum_{i\notin\operatorname{im}f}\frac1{c_i}.
\]
I would try the GAP Character Table Library’s `GetFusionMap` first; I do not know from memory whether that specific map is stored. A merely *possible* fusion is not a certificate unless the ambiguity is resolved or all possibilities give the same sum. For the independent Leech-module check, use representative matrices on even-order classes: a 2-Brauer character has no values there. The identity check gives \(2^{24}-1-98\,280-8\,386\,560=8\,292\,375\), but does not check the zero classes.

**Orthogonal lines.** G. E. Wall’s *On the conjugacy classes in the unitary, symplectic and orthogonal groups* (1963) is the relevant source for class parametrization and centralizer orders; D. E. Taylor’s *The Geometry of the Classical Groups* is useful for the spinor norm. At \(m=2\), the exceptional isomorphism \(\Omega_5(3)\cong\operatorname{PSp}_4(3)\) gives a small independent character-table route. Look for the actions of degrees **36 and 45**, not the degree-40 projective action. The analogous degree pairs are **351 and 378**, then **3240 and 3321**. For a matrix certificate, an entire retained \(SO\)-class can be counted at once: even if it splits in \(\Omega\), the ranks and represented values of the quadratic forms on its two eigenspaces are unchanged. Keep a separate derangement sum for each norm value.
