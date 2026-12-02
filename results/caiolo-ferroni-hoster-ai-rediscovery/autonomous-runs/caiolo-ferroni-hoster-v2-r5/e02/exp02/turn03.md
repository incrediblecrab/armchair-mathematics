REPORT:

**No counterexample occurs among the 10,278,011 admissible \((r,p,m)\) triples.** Every dual Chow polynomial in the proposed family has \(r-1\) **distinct, strictly negative** zeros. This rules out the hypothesis as a source of counterexamples, not Conjecture 7.3 in general.

The table gives the maximum omission count \(M=\binom pr/p\). For each pair \((r,p)\), the discriminant and leading coefficient of \(G_m\) have **no zeros anywhere on the real interval** \([0,M]\). Thus there is one cell and no integer breakpoints. The last column gives the squarefree Sturm variations for \(G_m\) at the representative \(m=0\).

| \(r\) | \(M,\ p=17\) | \(M,\ p=23\) | \(M,\ p=31\) | \((V(-\infty),V(0))\) |
|---:|---:|---:|---:|---:|
| 7 | 1,144 | 10,659 | 84,825 | \((3,0)\) |
| 9 | 1,430 | 35,530 | 650,325 | \((4,0)\) |
| 11 | 728 | 58,786 | 2,731,365 | \((5,0)\) |
| 13 | 140 | 49,742 | 6,653,325 | \((6,0)\) |

**Exact certificate.** Neither sandbox dispatch returned output. The exclusion follows instead by simplifying the pencil symbolically. In Proposition 6.9, the per-omission correction \(F^*(U_{r-1,r})-rF^*(U_{r-1,r-1})\) has constant term \(-1\), and the multiplier of each Eulerian summand changes by
\[
(r-j-1)\binom rj-r\binom{r-1}j=-\binom rj.
\]
Thus the correction is exactly \(-A_r(x)=-H^*(U_{r,r})(x)\).

Write \(P_{n,j}(t)\) for the descent enumerator of permutations on \(n\) letters beginning with \(j+1\) and having no consecutive descents. Write \(B_{n,j}\) for the same enumerator with a descent at position 1 forbidden. Removing the first letter gives \(B_{r,k}=\sum_{j=k}^{r-2}P_{r-1,j}\). Consequently Proposition 6.10, applied to \(U_{r,p}\) and \(U_{r,r}\), gives the explicit gamma polynomial
\[
G_m(t)=\sum_{j=0}^{r-2}c_j(m)P_{r-1,j}(t),\qquad
c_j(m)=\sum_{k=0}^{j}\binom{p-1-k}{r-1-k}-(j+1)m.
\]
The key is to take these **partial sums**: individual weights before summation can be negative, but every \(c_j\) is strictly positive. Indeed, the \(k=0\) term alone is \(rM\), so \(c_j(m)\ge(r-j-1)M>0\). The compatibility result used in the proof of Corollary 6.11 now gives real-rootedness. The constant term is \(rM-m>0\); the alternating permutation \(2,1,4,3,\ldots,r-1,r-2\) supplies a positive coefficient in degree \(d=(r-1)/2\). Hence all roots are negative and the degree never drops.

To certify that the discriminant never vanishes, the \(P_{n,j}\) have **no common negative zero**. Indeed, splitting on the second letter gives
\[
 B_{n,k+1}-B_{n,k}=-P_{n-1,k},\qquad
 P_{n,k+1}-P_{n,k}=-P_{n-1,k}+tB_{n-1,k}.
\]
At \(t=u<0\), a componentwise identity \(P_n=\lambda B_n\) with \(\lambda\le0\) would therefore give \(P_{n-1}=\frac{u}{1-\lambda}B_{n-1}\). Starting with a common zero (\(\lambda=0\)) and descending contradicts \(P_{1,0}=B_{1,0}=1\). Now if \(G_m\) had a multiple root \(u\), choose \(P_{r-1,j}(u)\ne0\). Both signs of a sufficiently small perturbation \(G_m\pm\epsilon P_{r-1,j}\) remain positive combinations and hence real-rooted. That is impossible: near a zero of multiplicity at least two, the equations \(G_m/P_{r-1,j}=\pm\epsilon\) cannot both retain the full multiplicity in real solutions. This proves simplicity. In particular the derivative Sturm chain has alternating signs at \(-\infty\) and all positive signs at zero, giving the variations tabulated above.

For a concrete endpoint, \((r,p,m)=(7,17,1144)\) gives
\[
G_m(t)=6864+436359t+1747559t^2+432003t^3.
\]
Here \(G_m(-1)=886061>0\) and \(512G_m(-1/8)=-10864139<0\), explicitly separating all three negative roots. In every row each negative gamma root lifts to two distinct negative reciprocal roots of \(H^*\); since \(2d=r-1\), these account for its full degree.
