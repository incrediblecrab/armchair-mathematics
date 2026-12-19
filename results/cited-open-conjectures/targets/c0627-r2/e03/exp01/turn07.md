REPORT:

**The mod-9 hypothesis is false, but the entire two-atom-plus-triple family at \(q=27\) is excluded as a counterexample to Conjecture 1.1.**

An explicit counterexample to the hypothesis is the second basis
\[
F=(e_1,e_2,e_3,e_4,(0,1,1,1,8)^\mathsf T)
\]
modulo 9, with first basis \(I\) and eight unmarked copies of each column of each basis. For every second-basis count vector \(t\in\{0,\ldots,8\}^5\), the unique first-basis counts giving sum zero are \(a=[-Ft]_9\). Across all \(59{,}049\) choices of \(t\), the numbers attaining lengths \(43,44,45,46\) were respectively **\(1560,0,0,2695\)**. Thus the exact indexed coefficients of the unmarked sequence satisfy \(N_{44}=N_{45}=0\).

The two zeros also have a short certificate. Put \(s=t_5\). The coordinate equations force the length \(L\equiv-s\pmod9\). For \(L=45\), this forces \(s=0\); each of the four duplicated axes then contributes either 0 or 9 terms, so \(L\le36\). For \(L=44\), it forces \(s=1\) and \(a_5=1\). Each of axes 2–4 must then contribute exactly 8 ordinary axis copies, since 17 exceeds the available 16. Axis 1 contributes 0 or 9, giving length 26 or 35, not 44.

**Exhaustive result.** Retaining every mod-3 reduction lacking length 15, including those attaining 14, yielded 264,920 reduction orbits. Exactly **3,600 ordered mod-9 bases**, in three orbits of sizes 600, 2,400 and 600, missed both 44 and 45. All other bases supply length 132 or 135 modulo 27 by tripling the counts.

For each exceptional orbit representative, the one-column test left 14,406 mod-27 lifts. **All 43,218 remaining cases** attained an unmarked core length in \(\{127,130,132,135\}\) using \(t=9v+u\) with \(u\) supported on two columns. The full zero-sum core has length 262, so complementing 127 or 130 gives 135 or 132, respectively. Adjoining the completing zero-sum triple to a length-132 witness gives 135. Hence **\(N_{135}>0\) for every lift and every completing triple** at the conjectured threshold of 265 terms. No counterexample to the paper’s conjecture was found; the exclusion is specific to this family.
