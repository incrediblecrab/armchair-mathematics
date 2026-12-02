REPORT:
**No counterexample among the first 24 specified \(E_8\) tops.** Both Bruhat bounds were nonredundant for every top. Of 698,380 comparable maximal pairs \((x,w)\), 7,159 had \(q_w(x)=0\), and 90 of those had a positive witness above \(x\). **All 90 had a positive maximal Bruhat cover of \(x\).** Degrees counted all 120 reflections, including the 30 fixing the weight pair; maximality was tested on the actual product \(tx\).

Exactly 84 of the 90 starts had an independent-displacement witness. Among those 84, **48 had one positive upward maximal reflection neighbor and 36 had two**. Thus the requested minimum is **one**, not zero.

An explicit minimum case is \(w=w_0u,\ x=w_0p,\ z=w_0h\), with Bourbaki reduced words in product order:
- \(u=\texttt{278765431}\)
- \(p=\texttt{243165423457654231435428765431}\)
- \(h=\texttt{4315423457654231435428765431}\)

Deleting letters 1 and 5 of \(p\) gives \(h\); positions \(6,10,22\text{–}28\) of \(h\) give \(u\). Hence \(x<z<w\). The two weight displacements from \(x\) to \(z\) have minor \(-2\) in fundamental-weight coordinates 2 and 5, so \(z\) is not a reflection neighbor. Nevertheless, with \(\ell(w)=111\), the complete upward maximal neighbor list exhibits a detector:

| Vertex | Length | \(d_w\) |
|---|---:|---:|
| \(x\) | 90 | 111 |
| \(s_6x\) | 91 | 111 |
| \(s_2x\) | 91 | 112 |
| \(z\) | 92 | 112 |

The independent witness occurs as hypothesized, but the second bound never removes the last detector in this test. The evidence favors §1.2 on these tops, not a general proof.
