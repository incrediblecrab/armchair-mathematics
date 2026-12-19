REPORT:

**No counterexample exists in the tested family.** At \(q=9,\ k=r=5\), every length-85 sequence on exactly twelve points of \(C_9^5\), each of multiplicity at most eight (\(B=0\)), has a 45-term zero sum. This settles the twelve-point \(B=0\) hypothesis, not Conjecture 1.1 in general.

The tripling screen tested a ternary zero sum of length 15 and jointly capped pairs of lengths \((3,3)\) and \((3,6)\). It allowed repeated ternary columns and lower affine ranks in the cores. After extension and deduplication, 289 configurations required a mod-9 lift test:

| Three smallest tripling caps \(\lfloor m_i/3\rfloor\) | Surviving configurations | Exact configuration–multiplicity cases | Unresolved |
|---|---:|---:|---:|
| \(0,1,2\) | 210 | 16,170 | 0 |
| \(0,2,2\) | 14 | 44,198 | 0 |
| \(1,1,1\) | 59 | 4,602 | 0 |
| \(1,1,2\) | 6 | 20,592 | 0 |
| **Total** | **289** | **85,562** | **0** |

For each exact case, translating a multiplicity-eight point to zero reduced the target to a zero sum of length **37 through 45** on the other eleven points. In a lifted pivot basis the six free columns have matrix \(F+3H\). For free counts congruent to \(u\) or \(-u\) modulo three, the unknown lift enters only through \(Hu\in\mathbb F_3^5\), with opposite signs. In **every** case, one pair \(\{u,-u\}\) supplied a feasible count vector for each of the **243** possible shifts. This covers all lifts, not a sample. Lower-rank full configurations are covered because their difference matrices factor, by Smith form over \(\mathbb Z/9\), through a matrix spanning modulo three; a witness maps to a witness with the same counts.

As an independent indexed check, take the following columns in order, writing each five-digit string as a vector:
`00000 28100 61200 82010 34020 52001 16111 37002 76222 88300 38300 50300`.
Give the first nine multiplicity eight and the last three multiplicities \(5,5,3\). This configuration survived tripling. Direct coefficient extraction gave
\[
N_{45}=51{,}739{,}840{,}165{,}502{,}277{,}792,
\]
matching the binomially weighted sum over **43,035** feasible count vectors. One such vector is \((8,8,7,7,0,7,0,0,1,2,4,1)\), contributing \(614{,}400\) indexed subsequences by itself.

Thus a twelve-point counterexample at these parameters would have to lie in the \(B=1\) branch, not among the tripling misses tested here.
