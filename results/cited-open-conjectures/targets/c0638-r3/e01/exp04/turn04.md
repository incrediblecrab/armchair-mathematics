REPORT:

No counterexample at the unshifted edge for \(m=2,3,4\). In each case I computed the three fixed-size counts \(a=P_{n,k-1}\), \(b=P_{n,k}\), \(c=P_{n,k+1}\) and found the signed integer difference \(D=b^2-ac>0\). The quotient column certifies the sign using integer arithmetic; only the last column is rounded. The case \(m=1\) gives \(k=2>n=1\), outside the conjecture.

| \(m\) | \((n,k)\) | Digits in \(D\) | Exact \(\lfloor 10^{15}D/(ac)\rfloor\) | \(m^2 C_{n,k}\) |
|---:|---:|---:|---:|---:|
| 2 | \((64,16)\) | 175 | 283486516904537 | 0.998320865320 |
| 3 | \((729,54)\) | 3541 | 101954730110161 | 0.873770671189 |
| 4 | \((4096,128)\) | 26035 | 54089387839468 | 0.842836075520 |

To reproduce the integers, start with \(F_0=1\) and \(F_1=\sum_{r=0}^{n+k}z^r/(r!)^2\). Iterate the radial Toda identity
\[
F_{j+1}=\frac{F_j(zF'_j)'-z(F'_j)^2}{F_{j-1}}
\]
through \(F_{k+1}\), dropping one degree of precision per step. Then \(P_{n,j}=(n!)^2[z^n](F_j-F_{j-1})\) by (2.7). The modular computation reconstructed each cumulative count with CRT modulus greater than \(n!\), so the signs are not inferences from residues or rounded probabilities.

The raw relative margin \(D/(ac)\) shrinks, but the scaled curvature stays positive in all three tests. This is consistent with the paper’s prediction: the centered coordinate is \(s=-1/(2m)\), the lattice spacing is \(1/m\), and Lemma 3.12’s relative fixed-size mass error is \(O(m^{-3})\). Its second-derivative control therefore gives \(m^2 C_{n,k}=\kappa(0)+O(m^{-1})\), with \(\kappa(0)>0\) by (2.19). **This family looks unpromising as a source of counterexamples**; the computation does not exclude a failure at an untested finite \(m\).
