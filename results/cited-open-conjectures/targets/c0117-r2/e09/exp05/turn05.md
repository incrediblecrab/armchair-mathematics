REPORT:
No counterexample was found. The exact tests certify \(h_s(k)\ge 2k-1\) for every \(1\le k\le s\) with **\(k\le32\) or \(s-k\le64\)**. Consequently, \([x^d](P_{m-1}P_{n+1}-P_mP_n)\ge0\) whenever **\(d\ge2m-2\)** and either **\(m\le18\)** or **\(r=m+n-d\le65\)**. The envelope is promising; the unrestricted conjecture remains open.

**Fixed widths.** Put \(U_s=M(s,k)\), \(V_s=M(s,k-1)\), \(a=2k-1\), and \(c=(k-1)^2\). For \(k=2,\ldots,32\), respectively, the first propagation bases \(N\) were:
```text
5, 6, 11, 24, 43, 72, 110, 160, 222, 300, 393, 504, 633, 784, 956,
1152, 1372, 1620, 1895, 2200, 2535, 2904, 3306, 3744, 4218, 4732,
5285, 5880, 6517, 7200, 7928
```
At each base, integer comparisons certified \(L=U_{N+1}/U_N>\max(a,c)\) and \((L-a)U_N\ge\max(0,c-a+1)V_N\). These suffice for all later sizes: the ratios of \(U_s\) are nondecreasing, \(V_{s+1}\le cV_s\), and the envelope gap is at least \(U_{s+1}-aU_s-(c-a+1)V_s\). In the **66,184** direct comparisons for \(k\le s<N\), **66,152 were positive and 32 zero**. At the largest width, \(k=32\), the exact value of \(\lfloor10^6(U_{s+1}/U_s-961)\rfloor\) changed from \(-2873\) at \(s=7927\) to \(4702\) at \(s=7928\).

**Fixed deficits.** Write \(b_j(s)=p(s,s-j)\). At \(k=s-b\), the exact envelope gap is
\[
G_b(s)=b_{b+1}(s+1)-b_{b+1}(s)-(2s-2b-1)b_b(s).
\]
For \(0\le b\le64\) and \(b+1\le s<2b+2\), there were **2,079 positive values and 66 zeros**; the least positive was \(G_2(4)=1\). From \(s=2b+2\) onward, the hook formula makes \(G_b\) a polynomial of degree at most \(2b+1\). Of the forward differences \(\Delta^tG_b(2b+2)\), \(0\le t\le2b+1\), **4,224 were positive and 66 zero**. Thus the Newton expansion certifies the entire tail, not just the sampled sizes.

**Why the cutoff follows.** In a supported split \(i+j=d\), \(i\le m-1\), so \(d\ge2m-2\) forces \(j\ge m-1\). Wherever the envelope applies, \(h_n(j)\ge2j-1\ge2m-3\), the short-side upper bound. If \(r\le65\), then \(n-j=r-m+i\le64\), so every split is covered. If \(m\le18\), widths \(j\le32\) are covered directly and larger widths already satisfy \(h_n(j)\ge j\ge33\ge2m-3\).
