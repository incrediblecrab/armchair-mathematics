REPORT:
No counterexample. All **1,433 ordinary coefficients** of the three specified minors are strictly positive, including all **700** tested at \(6\le k\le D/2\). Each coefficient list is symmetric and increases strictly from \(k=0\) to its unique maximum at \(k=D/2\).

| \((r,s)\) | Degree \(D\) | Positive coefficients | Positive for \(6\le k\le D/2\) | Middle coefficient mod \(10^{12}\) |
|---|---:|---:|---:|---:|
| \((6,32)\) | 222 | 223/223 | 106/106 | 261121919488 |
| \((10,32)\) | 410 | 411/411 | 200/200 | 502051364864 |
| \((6,128)\) | 798 | 799/799 | 394/394 | 962117880320 |

From (8.1), I used \(C_n(t)=P_{n+1,1}(1,t)=\prod_{h=1}^n(h+(n+1-h)t)\) and computed \(c_k=[t^k]\det[C_{s+i+j}(t)]_{0\le i,j<r}\). By homogeneity, \(c_k\) is exactly the joint coefficient of \(a^{D-k}b^k\). Root-of-unity interpolation and centered CRT recovered each signed integer: the combined modulus exceeded \(2r!(N+1)^D\), with \(N=s+2r-2\), because each unsigned permutation product has coefficient sum at most \((N+1)^D\). The reconstructed lists also matched independent exact determinants at \(t=1,2\).

The predicted cancellation was real: at \(t=1\), \(\lfloor\log_2(\operatorname{per}/\det)\rfloor\) was respectively **72, 190, and 100**. It did not produce a negative bulk coefficient. These three shifts are therefore ruled out as counterexamples; the result supports, but does not prove, Conjecture 8.1.
