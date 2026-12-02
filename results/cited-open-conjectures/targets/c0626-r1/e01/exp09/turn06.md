REPORT:

**No counterexample was found.** The cyclic transfer computation rules out the entire ternary two-run family at every proposed rank, and two quaternary motif families at every repetition count. The unrestricted quaternary motif remains open.

In both constructions \(q\mid D(G)\). At \(k=D(G)/q\), a counterexample would require a sequence of length \(2D(G)-1\) with \(N_{D(G)}=0\). I tested this using the cyclic transfer trace: each indexed local subset of size \(j\) and totals \((X,Y,H)\) contributes \(z^jw^H\) to entry \((-X-t,Y)\), with carries modulo \(q\) and \(w^q=1\). Summing the \(z^Dw^t\) trace coefficient over \(t\) gives \(N_D\). Boolean coefficient support suffices to decide whether this exact integer is zero.

**Ternary.** For \(A^aB^bC\), with both runs nonempty, I allowed all 495 four-term blocks for each of \(A,B\) and all 1,287 five-term defects \(C\) over \(\langle e_i,e_{i+1}\rangle\). At ranks \(7,16,25,34\), all **23,335,690,950** ordered cases had \(N_{2r+1}>0\). This extends to every \(r=9m+7\): for every block \(A\), the support of \(z^{36}A^j\) was contained entrywise in that of \(A^{j+18}\) for some \(j\le2\), hence for all \(j\ge2\) by multiplication. At \(r\ge43\), one run has length at least 21. Shortening it by 18 reaches a smaller rank, and the inclusion restores exactly the 36 degrees needed for the larger target.

**Quaternary.** In multiplicity order \((e_i,u-e_i,f_i,u-f_i)\), every eight-site motif from either alphabet below had \(N_{24m+4}>0\) for **every \(m\ge1\)** and every seven-term defect over the four types.

| Site alphabet | Ordered motif–defect cases |
|---|---:|
| \((a,a,3-a,3-a)\), \(0\le a\le3\) | 7,864,320 |
| All six permutations of \((3,3,0,0)\) | 201,553,920 |

The all-\(m\) certificates insert \(p\) motif copies at a matching carry, adding degree \(24p\) and \(H=0\bmod4\). After the one- and two-copy tests, 752 cases per alphabet remained; eight-copy insertions worked for each after checking all eight base residues. A broader scan allowing two arbitrary sites of combined length 12 among six \((3,3,0,0)\) sites also found no zero at \(m=1,2\); 144 reduced cases lacked an all-\(m\) certificate in that scan.

The **near miss** shows why the extra term matters. At \(r=9\), taking \((3,3,0,0)\) at all nine sites gives \(N_{28}=0\), but length 54 rather than the required 55. Adding one \(e_i\) or \(u-e_i\) gives exactly **5,361,965,980** indexed 28-term zero sums; adding one \(f_i\) or \(u-f_i\) gives **4,332,965,220**. Thus none of the four local repairs preserves the obstruction. The evidence is against these constructions, not a proof of the conjecture.
