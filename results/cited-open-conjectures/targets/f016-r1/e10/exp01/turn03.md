REPORT:

**No counterexample exists in the proposed family for \(h=2\) or \(h=3\).** At \(N=4\), every compatible invariant corner deletion gave nonnegative multiplicities in every degree. This includes all **279,936** deletion families at \((h,r)=(3,4)\). The exclusion extends to every rank on these two ground sets and every multiple of \(4\), but does not settle Question 3.10 in general.

Let \(q=t^{1/4}\). For each degree \(k\) and irreducible \(\chi\), I computed the uncut multiplicity \(b_{\chi,k}\) and the multiplicity \(w_{\chi,k}(O)\) removed by deleting one internally compatible corner orbit \(O\). In every test,
\[
b_{\chi,k}-\sum_O\max(0,w_{\chi,k}(O))\ \geq\ 0.
\]
Thus **even ignoring conflicts between different orbits** never allowed enough loss to make a multiplicity negative. No optimization was needed.

| \(h\) | \(r\) | Eligible corner orbits | Compatible families, including empty | Uncut top \(q\)-degree | Least interior lower bound: linear / nonlinear |
|---:|---:|---:|---:|---:|---:|
| 2 | 3 | 0 | 1 | 29 | 1,468 / 6,278 |
| 2 | 4 | 5 | 24 | 30 | 1,039 / 4,441 |
| 3 | 3 | 0 | 1 | 58 | 592,667 / 4,831,568 |
| 3 | 4 | 21 | 279,936 | 60 | 2,158,197 / 17,476,879 |

The last column takes the minimum over \(5\leq k\leq\text{uncut top}-4\); all other degrees were checked too. The full computation covered \(2\leq r\leq |X|/2\): **31,258 degree–irreducible pairs** across ten \((h,r)\) cases. Complementation gives the higher ranks. At rank one, transitivity precludes a nonempty admissible deletion, leaving the simplex.

**Exact computation.** For a permutation \(g\) with cycle lengths \(L\), the uncut fixed count was
\[
[z^{mr}]\prod_{\ell\in L}(1+z^\ell+\cdots+z^{m\ell}).
\]
For each \(g\)-stable deleted corner \(C\), I subtracted \(\sum_{s=0}^{m-1}p_C(s)p_{X\setminus C}(s)\). These losses are disjoint: for distinct admissible \(C,D\), one has \(x(C)+x(D)\leq m(r+|C\cap D|)\leq 2m(r-1)\). I multiplied the resulting series by \(\prod_{\ell\in L}(1-q^{4\ell})\) and took integer character inner products against all \(2^{2h}\) linears and the unique degree-\(2^h\) irreducible. Checking through \(k=4|X|\) suffices by Remark 3.9 and Proposition 2.28.

**Independent check.** For \(h=2,r=4\), index \((x,y)\) by \(2x+y\) and delete the orbits of bitmasks `0x0f`, `0x33`, `0x3c`, `0x55` (14 corners). Direct enumeration against all 14 inequalities, without the loss formula, gave the following \(q^5\) traces: \(111118,62,2182,2,118\), on respectively \(1,7,6,12,6\) group elements. All 17 character multiplicities agreed with the orbit-loss calculation; the trivial multiplicity was \(3918\), the smallest linear multiplicity was \(3327\), and the nonlinear multiplicity was \(13882\).

Finally, the extension from \(4\) to \(4u\) is exact: in the common variable \(q\), the additional determinant factor is the graded permutation character on digit vectors \(d\in\{0,\ldots,u-1\}^{X}\), graded by \(4\sum_x d_x\). It preserves effectiveness. Increasing \(N\) therefore cannot revive this counterexample strategy for either tested group.
