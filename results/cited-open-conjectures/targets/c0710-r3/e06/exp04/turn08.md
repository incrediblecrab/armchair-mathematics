REPORT:

No counterexample. Of 5,632 primitive symmetric six-hit shapes of span at most 56, split 2-descent certified rank zero for 2,193 first quotients and 64 second quotients, with 56 in common. **All 2,201 settled shapes have an empty positive-slope list.** Enumerating their rational torsion produced just one rational \(z>c\): \(z=50\) for \((20,30,34)\). Its slope \(1/8\) gives \(A=64,q=8\), but the required term at index 2 is \(80\), not a square.

**Reproducible all-slopes certificate.** For \((4,22,26)\), the six indices are \((0,2,11,15,24,26)\). Put \(D=4^2 22^2 26^2\). The second quotient in \(X=-D/z^2\) has roots \((-327184,-10816,-7744)\). Substituting \(x=(X+327184)/16\) gives \(y^2=x(x^2+Ax+B)\) with \((A,B)=(-39738,394767945)\); its 2-isogenous curve has coefficients \((79476,36864)\). For each curve, testing signed squarefree \(d\mid B\) in
\[
w^2=d u^4+A u^2v^2+(B/d)v^4
\]
at the real place and modulo \(256,81,125,121,169\), with \((u,v)\) primitive locally, leaves respectively \(\{1,13,165,2145\}\) and \(\{1\}\). The isogeny descent formula gives \(2^{r+2}\le4\), hence rank zero. Full rational 2-torsion and the order-three point \((X,Y)=(0,D)\) give torsion group \(\mathbf Z/2\times\mathbf Z/6\) by Mazur’s theorem. Its finite \(X\)-coordinates are \(-327184,-100672,-18304,-10816,-7744,0,118976\). None lies in the required open interval \((-7744,0)\).

**Survivor overlap.** Using the reported four-shape totals to reconstruct all 9,119 four-index cuts, the 24 cuts for \(T\) then remove 820 translated 13-sets, including the supplied survivor \(S\). After those cuts, the symmetric exclusions cover 88,724 further 13-sets; \((4,22,26)\) leads with 5,576. These are **upper bounds** on coverage after the old five-index cuts: their 119 shape names were unavailable. Only \(S\) was certified to survive those cuts among the 820; no exact post-five ranking was established.

**Bounded search, incomplete.** For \((3,17,25)\), the 256 first-quotient coordinates from \(kP\) plus rational 2-torsion, \(1\le k\le64\), gave exactly one lift: \(z=325/12\), \(A=625,q=600\), with six roots \(25,55,85,95,115,125\). The 57-term window counts were 9 for starts \(-31\) through \(-23\), 10 for \(-22\) through \(-18\), 11 for \(-17\) through \(-7\), and 12 for \(-6\) through 0. Thus the best window **ties** \(Q(57;24,1)=12\), as expected from \(625+600i=25[1+24(i+1)]\). The two-quotient method is productive for exclusions, but these results neither produce a win nor prove the conjecture, even at \(N=57\).
