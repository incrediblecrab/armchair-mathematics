REPORT:

**No counterexample: the proposed \(s=17\) four-sheet lift is impossible, even without order-11 symmetry.** The Golay construction produced 759 octads and 77 residual hexads. Their disjointness graph has 616 edges and satisfies \((2I+G)^2=16I+4J\), so the collapsed incidence counts pass.

The obstruction appears on the sheet vector \(q=(1,-1,1,-1)\). Exact enumeration gives the allowed adjacent offset pairs \((0,3),(1,2),(2,1),(3,0)\). A shift by \(x\) acts on \(q\) as \((-1)^x\), while the two diagonal offsets cancel. Thus on vectors \(u_{i,t}=v_iq_t\), the incidence matrix acts by a skew-symmetric \(77\times77\) matrix \(S\). Its odd order forces \(\det S=0\). But the required identity \(AA^\mathsf T=17I+J-P\) restricts to \(SS^\mathsf T=16I\), since \(J\) vanishes and the antipodal shift \(P\) fixes \(q\). The Gram determinant would have to be both **zero and \(16^{77}=2^{308}\)**.

With order-11 symmetry imposed, even the sum congruences fail before the all-different test. The 210 equations in 56 variables gave 44 unit pivots and one \(2\)-pivot modulo 4. Index hexads by increasing coordinate bitmask and unordered nonedge orbits from zero by their lexicographically least pair \(i<j\). Weight the equations \(\sum_c(x_{ic}-x_{jc})\equiv2\pmod4\) at indices \((15,19,25,26,34,38,39,40,46,50)\) by \((1,3,3,1,1,3,3,2,3,1)\), respectively. After substituting the reverse offsets \(3-x\), every variable coefficient cancels, leaving \(0\equiv2\pmod4\).

This rules out the specified lift, not every regular antipodal plane of order 17. Payne’s conjecture is not refuted.
