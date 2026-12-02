REPORT:

**No counterexample occurs for \(4\le n\le12\).** For \(\mathrm{PSU}_n(2)\) acting on unordered orthogonal frames of nonsingular lines, the derangement proportion increases strictly across the tested dimensions. Its unique minimum is
\[
\delta_4=\frac{10044}{25920}=\frac{31}{80}
=\frac{89}{325}+\frac{591}{5200}.
\]
This rules out the proposed frame actions, but does not settle Question 2.24.

| \(n\) | Distinct determinant-one \(U_n(2)\)-types fixing a frame | Exact derangement proportion |
|---:|---:|---:|
| 4 | 16 | 31/80 |
| 5 | 33 | 2819/5280 |
| 6 | 66 | 164503/236544 |
| 7 | 125 | 17029338521/21970206720 |
| 8 | 231 | 677378290333/800343244800 |
| 9 | 412 | 98821512551669561/109000347195801600 |
| 10 | 720 | 60002017026821383468133/64228236584431701196800 |
| 11 | 1227 | 504170973344316005935046801/526414627046002223008972800 |
| 12 | 2056 | 136077225812653443575577558579281/140152630304727631853908918272000 |

An element fixes a frame exactly when it is monomial in an orthonormal basis. I enumerated colored cycles \((\ell,z)\) with \(\sum\ell=n\) and \(\prod z=1\). Each cycle contributes one Jordan block of size \(2^{v_2(\ell)}\) at each distinct root of \(t^\ell-z\). Grouping roots into \(\alpha\mapsto\alpha^{-2}\) orbits and deduplicating the resulting types counts each covered \(U_n(2)\)-class once. The frame stabilizer realizes all three determinants, so \(SU_n(2)\) is transitive on frames. Each covered class contributes \(3/|C_{U_n(2)}(g)|\) to \(1-\delta_n\); quotienting by central scalars leaves the proportion unchanged.

**Certificate for the minimum.** At \(n=4\), exactly four determinant-one types miss the stabilizer: the degree-four eigenvalue orbit of order \(5\), and \(J_3(a)\oplus J_1(1)\) for the three \(a\in\mathbb F_4^\times\). Their full unitary centralizer orders are \(15\), \(36\), \(36\), and \(144\), giving \(\delta_4=3(1/15+2/36+1/144)=31/80\).
