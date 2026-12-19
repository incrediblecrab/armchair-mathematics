REPORT:

**The one-light packet hypothesis is false.** There is a rank-5 \((9,8)\) placement of 635 terms for which **each** of the three light types, tested separately with all nine heavy types, gives indexed packet counts \((N_8,N_{40})=(0,0)\). It is **not** a counterexample to the paper’s conjecture: two light types together give an explicit 320-term zero-sum.

In \(C_{64}^5\), let \(e_1,\ldots,e_5\) be the standard basis and \(u=e_4+e_5\). In the following order, take
\[
H=(0,e_1,e_2,e_3,e_4,e_5,u-e_1,u-e_2,u-e_3),\qquad
L=(e_4-e_3,e_5-e_3,u-2e_3).
\]
Use 38 copies of \(0\), 63 of each other heavy label, and 31 of each light label: \(38+8\cdot63+3\cdot31=635\). The heavy parities span affine rank five. The map \(x\mapsto(x_1+x_2,x_4,x_5)\) partitions the twelve labels into six two-label fibers.

**Why every single light fails.** Modulo 8, each nonzero heavy label has coordinate sum 1; zero and all three light labels have coordinate sum 0. With only one light type, at most \(4+3=7\) packets come from zero and that light. In an 8- or 40-packet zero-sum, their number must be divisible by 8, so it must be zero. Now let \(y_i\) count packets of \(u-e_i\). Coordinate balance forces exactly \(y_i\) packets of \(e_i\) for \(i=1,2,3\), since all counts are at most 7. It also forces equal counts \(r\) of \(e_4,e_5\), with \(r+\sum_i y_i\equiv0\pmod8\). The length is therefore \(2(r+\sum_i y_i)\), divisible by 16. Neither 8 nor 40 is possible.

**Exhaustive search.** The distinct heavy parities gave six unmarked affine orbits. Counts below use one representative per marked parity orbit; the last column counts normalized heavy lifts paired with a light label for which all three copies still fail.

| Heavy packet capacities | Marked orbits | Mod-4 survivors | Mod-8 heavy survivors | Heavy/light pairs surviving |
|---|---:|---:|---:|---:|
| One 4, eight 7s | 15 | 30,331 | 3,544 | 290,908 |
| One 5, one 6, seven 7s | 45 | 86,939 | 4,302 | 5 |

With all three lights available, the displayed placement has indexed packet counts \(N_8=0\) and \(N_{40}=104{,}784{,}554{,}927{,}052\). One 40-packet witness, in the displayed order, is
\[
(4,0,4,7,7,7,0,4,3;\;2,2,0).
\]
Multiplying these counts by eight gives 320 original terms summing to zero. Thus the computation rules out the **one-light exclusion**, not the conjecture.
