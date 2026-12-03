REPORT:

**No counterexample.** For the specified \(E_8\) top and for \(w=w_0s_2s_4\) in every even \(D_n\), \(n\ge8\), every zero-defect base with a positive witness above it has a **positive eligible Bruhat cover**. This rules out the two-cut hypothesis as a source of counterexamples, not the general assertion.

| Group | \(\ell(w)\) | Maximal representatives tested | Zero bases in \(I_w\) | Decisive bases | Exactly 1 / 2 positive eligible neighbors |
|---|---:|---:|---:|---:|---:|
| \(E_8\) | 118 | 30,240 | 600 | 24 | 12 / 12 |
| \(D_8\) | 54 | 6,720 | 104 | 8 | 4 / 4 |
| \(D_{10}\) | 88 | 20,160 | 152 | 8 | 4 / 4 |

For the degree count, \(tv\le w_0s_i s_j\) exactly when a reduced word for \(w_0tv\) contains both commuting letters. Eligibility was tested on the **actual product** \(tv\), not its coset maximum.

**\(E_8\).** The proposed \(z\) has degree 119, but no zero base lies below it. In fact, none of the 45 maxima with a shared escape label lies above a zero base. Every positive maximal witness above the 24 decisive bases has just one escape, through node 8.

An explicit near miss shows why checking only simple reflections would give a false counterexample. In the hypothesis’s numbering, take
\[
\gamma=(2,3,4,6,5,4,3,1),\qquad \delta=(0,1,1,2,2,2,2,1),
\]
and \(x=w_0u\), where \(u\) is the minimal lift with \((u\omega_1,u\omega_8)=(s_\gamma\omega_1,s_\delta\omega_8)\). Then \(\ell(x)=76\), and precisely \(\gamma,\delta\) escape, so \(d_w(x)=118\). Of its 42 upward products in \(I_w\), 10 have degree 118 and 32 have degree 119. **Only two are eligible:** \(s_7x\), of degree 118, and \(s_\eta x\), of degree 119, where \(\eta=(1,0,1,1,1,1,1,0)\). Both have length 77; at \(s_\eta x\), only \(\delta\) escapes.

**Even \(D_n\).** The rank-uniform check uses the flag \(u(\omega_2+\omega_4)\). At a zero base its four-weight is one reflection from dominant, so at most one coordinate beyond position 4 is occupied. Testing another reflection requires at most two further coordinates. Keeping those tail indices in order therefore exhausts the transition types in seven slots. Of the \(8+24(n-4)\) zero flags, only eight can reach positive defect; four have one positive eligible neighbor and four have two. The proposed \(D_8\) seed has two, labeled \(e_4-e_5\) and \(e_3-e_5\), both of degree 55.

The rejection count nevertheless grows without bound. Take \(x=w_0u\) with signed window \(u=(1,3,-4,-2,5,\ldots,n)\), and put \(m=n(n-1)\). Exactly \(e_2-e_3\) and \(e_2+e_4\) escape at \(x\), giving \(d_w(x)=m-2=\ell(w)\). All \(4(n-4)\) upward products in \(I_w\) have degree \(m-1\), but **only \(s_4x\) is eligible**. At \(n=32\), that is one surviving cover out of 112 positive products.
