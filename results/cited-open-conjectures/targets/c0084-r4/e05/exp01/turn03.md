REPORT:

**The strengthened parabolic assertion is false in \(F_4\). The proposed lift to \(E_6\) does not give a counterexample.**

Label the \(F_4\) Coxeter chain \(A\!-\!B\!-\!C\!-\!D\), with successive edge orders \(3,4,3\), and take \(J=\{B,C\}\). The following are reduced words:

| Element | Reduced word | Length | \(d_w\) | Right descents |
|---|---|---:|---:|---|
| \(x\) | `ABCDCBACBDCB` | 12 | 22 | \(B,C\) |
| \(z\) | `ACBCBDCBACBDCB` | 14 | 23 | \(B,C\) |
| \(w\) | `BACBACBCDCBACBCDCBACBC` | 22 | 22 | \(B,C\) |

Thus all three belong to \(M_J\). The displayed word for \(z\) occupies positions \(2,3,4,6,7,9,10,11,12,13,14,16,17,18\) of \(w\); deleting letters 2 and 5 from \(z\) gives \(x\). Hence \(x<z<w\), with \(q_w(x)=0\) and \(q_w(z)=1\).

**Complete neighbor certificate.** Use Euclidean simple reflection normals \(A=e_2-e_3,\ B=e_3-e_4,\ C=e_4,\ D=(1,-1,-1,-1)\). These are **all** upward neighbors \(s_nx\le w\); only the first four retain \(J\).

| Left reflection normal \(n\) | \(\ell(s_nx)\) | Right descents | \(d_w(s_nx)\) |
|---|---:|---|---:|
| \((0,0,1,-1)\), reflection \(B\) | 13 | \(B,C\) | 22 |
| \((0,0,0,1)\), reflection \(C\) | 13 | \(B,C\) | 22 |
| \((0,0,1,0)\), reflection \(BCB\) | 15 | \(B,C\) | 22 |
| \((0,0,1,1)\), reflection \(CBC\) | 15 | \(B,C\) | 22 |
| \((1,1,1,-1)\) | 13 | \(B,D\) | 22 |
| \((1,-1,1,-1)\) | 13 | \(C\) | 23 |
| \((0,1,0,1)\) | 13 | \(B\) | 23 |
| \((1,0,0,1)\) | 13 | \(A,C\) | 22 |
| \((0,1,1,0)\) | 15 | \(B\) | 22 |
| \((1,-1,1,1)\) | 15 | \(C\) | 22 |

The two positive neighbors lose opposite required descents. In particular, the ordinary lookup criterion detects the defect, but **no eligible parabolic neighbor does**.

To reproduce the degrees, represent \(g\) by \(g(11,5,3,1)\). Starting with that base vector, read the word for \(w\) right to left, replacing the current set \(I\) by \(I\cup sI\) at each letter \(s\). The resulting ideal has 1,064 vectors. Count the reflected vectors in it using the 24 normals \(e_i,\ e_i\pm e_j\ (i<j),\ (1,\pm1,\pm1,\pm1)\). At \(x=(-3,-1,11,5)\) the only missing normals are \((1,0,1,0)\) and \((1,1,1,1)\); at \(z=(-3,-5,11,-1)\) only \((1,0,1,0)\) is missing.

This was the unique failing pair among 396,809 comparable \(F_4\) pairs tested with \(J=D_R(x)\cap D_R(w)\). Under \(A=ae,\ B=bd,\ C=c,\ D=f\), its lifted bottom already has degree \(35>\ell(w_{\rm lift})=33\). All 1,001 priority pairs likewise lifted to positive bottom defect. Across **all** folded endpoint pairs, searching the full ambient \(E_6\) intervals with all 36 reflections found 824 zero-defect bottoms with a positive witness; every one had a detector fixed by the folding involution.
