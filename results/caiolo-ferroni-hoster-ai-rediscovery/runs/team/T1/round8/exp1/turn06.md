REPORT:

**No counterexample in H1.** For each \((a,b)=(3,3),(3,5),(5,5)\) and every integer \(4\le m\le100\), the dual Chow polynomial has exactly \(m+a+b-4\) **distinct, strictly negative** zeros. This covers 291 matroids, including a case where both long lines contain 103 of the 106 elements. The shared parallel class did not destroy root separation.

For the requested \(m=4,8,12,16,20,24\), the square-free Sturm variations of \(G\) at \((-\infty,0,+\infty)\) were **\((d,0,0)\)** in every case, with \(\deg G_{\rm sf}=\deg G=d\):

| \((a,b)\) | \(d\), in order of increasing \(m\) |
|---|---|
| \((3,3)\) | 3, 5, 7, 9, 11, 13 |
| \((3,5)\) | 4, 6, 8, 10, 12, 14 |
| \((5,5)\) | 5, 7, 9, 11, 13, 15 |

**Exact polynomials.** A compact formula gives all rows. Put \(r=m+a+b-3\) and partition \([r+1]\) into consecutive blocks of sizes \(a-1,b-1,m\). Sum over permutations \(\pi\) whose descent set contains the final position \(r\) and has no consecutive positions. Let \(s\) be its number of descents, and \(u_A,u_B\) the within-block ranks, starting at one, of the last letters appearing from the first and second blocks. Then
\[
H^*_M(x)=\sum_\pi u_Au_B\,x^{s-1}(1+x)^{r+1-2s}.
\]
This weighted permutation count uses the description of \(M\) as the one-step truncation of \(U_{a-1,a}\oplus U_{b-1,b}\oplus U_{m,m}\). It agreed coefficient-for-coefficient with the binomially weighted flat recursion in all 63 cases through \(m=24\). For example, at \((a,b,m)=(3,3,4)\),
\[
H^*_M(x)=24(1+x^6)+2047(x+x^5)+17543(x^2+x^4)+34066x^3.
\]

**Separation strengthened beyond the Sturm test.** Write \(H^*_M(x)=(1+x)^{r-1}G(x/(1+x)^2)\). In all 291 cases, if \(e_i\) and \(z_i\) are the increasing root magnitudes of the rank-\(r\) Eulerian gamma polynomial and \(G\), respectively, exact sign tests gave
\[
e_1<z_1<e_2<z_2<\cdots<e_d<z_d.
\]
There is also a rational certificate depending only on rank: round each of \(e_2,\ldots,e_d\) down to the grid \(2^k(1+j/8)\), \(0\le j<8\). At the resulting cuts \(q_1,\ldots,q_{d-1}\), all **7,785** inequalities \((-1)^iG(-q_i)>0\) held. Together with the signs at zero and negative infinity, these isolate every gamma root. Each produces two distinct negative reciprocal zeros of \(H^*\), with one additional zero at \(-1\) when \(m\) is odd.

H1 is unpromising as a counterexample source: even as both lines approach full size, the same rank-based separators work. This supports Conjecture 7.3 but does not settle it for untested parameters or other matroids.
