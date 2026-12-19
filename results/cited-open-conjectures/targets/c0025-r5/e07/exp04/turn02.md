REPORT:

**\(\mathrm{PSU}_{12}(2)\) on nondegenerate Hermitian planes is not a counterexample.** The action has degree \(977582161920\), and its exact derangement proportion is
\[
\delta=\frac{2763632847981301314399555997}{4994849768517297078534144000}
>\frac12>\frac{89}{325}.
\]
The same calculation gives \(570055/1064448\) in dimension 6 and \(526746922426799/950584423219200\) in dimension 9. The proportion dips slightly from dimension 9 to 12, but all three exceed \(1/2\). This rules out the proposed parameter, not a counterexample in another action.

**Certificate.** Take \(\mathbb F_4^{12}\) with Hermitian form \(h(v,w)=\sum_i v_iw_i^2\). A plane is fixed exactly when it splits off as a nondegenerate invariant summand: its orthogonal complement is then invariant too. The full unitary plane stabilizer is \(U_2(2)\times U_{10}(2)\). It realizes every determinant, so \(SU_{12}(2)\) is also transitive, and its three central scalars fix every plane.

Of the \(30225\) full-unitary conjugacy classes, \(10115\) have determinant one, and **\(1472\)** of those fix no plane. The retained elementary-divisor types are exactly those with **no part of size 2 at a scalar eigenvalue and at most one part of size 1 across all three scalar eigenvalues**. There is no length-2 eigenvalue orbit under \(x\mapsto x^{-2}\), so these exclusions exhaust the possible plane summands. As an independent check, taking all orthogonal sums of a \(U_2(2)\) type and a \(U_{10}(2)\) type recovered precisely the rejected classes, before filtering by determinant.

Here are all retained profiles and their exact contributions to \(\delta\). A profile lists each nonscalar eigenvalue-orbit length \(d\) repeated by the weight of its partition; \(\varnothing\) means all eigenvalues are scalar. Counts are determinant-one **full-unitary** classes, so no class-splitting convention in \(SU\) or \(PSU\) is needed.

| Profile | Classes | Mass | Profile | Classes | Mass |
|---|---:|---:|---|---:|---:|
| (12) | 111 | 37/455 | (5) | 78 | 581/45056 |
| (11) | 186 | 62/683 | (5,3) | 48 | 5/396 |
| (9) | 54 | 1/38 | (5,3,3) | 30 | 46/6237 |
| (9,3) | 38 | 2/81 | (5,4) | 18 | 1/110 |
| (8) | 120 | 5/136 | (5,4,3) | 12 | 4/495 |
| (8,3) | 60 | 4/153 | (4) | 54 | 1501/163840 |
| (8,4) | 30 | 2/85 | (4,3) | 24 | 1/144 |
| (7) | 72 | 15/688 | (4,4) | 36 | 11/1360 |
| (7,4) | 54 | 6/215 | (4,4,3) | 18 | 22/3825 |
| (7,5) | 36 | 12/473 | (4,4,4) | 10 | 627/193375 |
| (6) | 54 | 51/3584 | (3) | 42 | 193/36864 |
| (6,3) | 18 | 1/126 | (3,3) | 24 | 1135/290304 |
| (6,3,3) | 15 | 23/3969 | (3,3,3) | 18 | 256/96957 |
| (6,5) | 54 | 2/77 | (3,3,3,3) | 4 | 64/107163 |
| (6,6) | 18 | 36/3185 | \(\varnothing\) | 136 | 32160486809/4123168604160 |

To reproduce the masses, for each \(1\le d\le12\) take the exact-length-\(d\) orbits \(o\) of \(e\mapsto-2e\bmod (2^d-(-1)^d)\). Assign each a partition \(\lambda_o\), allowing the empty partition. Keep total dimension \(\sum_o d|\lambda_o|=12\), determinant exponent \(\sum_o(-1)^{d+1}e_o|\lambda_o|\equiv0\pmod3\) for orbit representatives \(e_o\), and the scalar-part filter above. For \(Q=2^d\), the centralizer factor of an orbit with partition \(\lambda\) and part multiplicities \(m_i\) is
\[
C_o=Q^{\sum_j(\lambda'_j)^2}
\prod_{i\ge1}\prod_{j=1}^{m_i}\left(1-\frac{(-1)^{dj}}{Q^j}\right).
\]
Each retained type contributes \(3/\prod_o C_o\): the factor \(3\) conditions on determinant one, and passage to the central quotient leaves the proportion unchanged. Before the plane filter, the computed full-unitary mass in each of the three determinant fibers was exactly \(1/3\).
