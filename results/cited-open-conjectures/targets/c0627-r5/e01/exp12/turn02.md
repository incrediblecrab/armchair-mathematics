REPORT:

**No counterexample exists in the proposed family.** For every \(q=3^a\ge9\), every invertible affine \(F,H\), and all allowed \(m,n\), the cyclic sequence has a zero-sum subsequence of length \(2(m+n)q\). Shared-coordinate cancellation rules out this construction, not the conjecture.

The exact computation needed only three boundary residues: \(0,h,2h\), where \(h=q/3\). For a block with linear part \(A\), let \(U,V\) be the reductions modulo 3 of \(A^{-1}(-e_1),A^{-1}e_3\). For a transition \(s\to t\), take \(x=[sU+tV]_3\) entrywise in \(\{0,1,2\}\), and \(w=[-\sum_j x_j]_3\). Selecting multiplicities \((hw,hx_1,hx_2,hx_3,0)\) in the stated block order gives length \(dq\), where \(d=(w+\sum_j x_j)/3\). A second valid selection uses one \((1,1,1)\), replaces each \(hx_j\) by \([hx_j-1]_q\), and increases \(hw\) by 2. Its length is \((d+\#\{j:x_j=0\})q\). Both selections have local sum \((-hs,0,ht)\); their lengths are multiples of \(q\), so affine translations do not affect that sum.

The \(26\cdot24=624\) independent ordered pairs \(U,V\) gave **116 distinct transfer matrices**. Exact support multiplication found a closed path of the target length for **all 389,376 ordered pairs of block parameters** in each base case \((m,n)=(1,1),(1,3),(2,2),(2,3),(3,1),(3,2)\). Every matrix also admitted a three-block loop of length \(6q\) at **every** boundary state. Inserting that loop increases either run by three and the selected length by exactly \(6q\), covering all remaining allowed run lengths.

As a full indexed-count check, at \(q=9,\ m=n=1,\ F=\mathrm{id}\), and \(H(x,y,z)=(x+2y+z+1,y+z+2,x+z+4)\), the unrestricted trace gave **\(N_{36}=490{,}266{,}822{,}168{,}936\)**.
