REPORT:

**No counterexample was found.** At \(k=r=5\), the complement test ruled out this construction for **every** basis \(F\) and every \(h\) at \(q=3,4,5,7,8\). The short atom was needed either whole or not at all, so changing \(h\) cannot rescue any of these cases.

Writing \(H=5(q-1)\), the two long atoms form a zero-sum core of length \(2H+2\). A core zero sum of any length in \(\{H-3,H,H+2,5q\}\) therefore suffices, by complementation or by adjoining the three-term short atom. Searching bounded column counts with the standard-basis mark optional, the largest independent sets of \(F\)-columns still missing all four lengths had sizes \(3,2,3,4,3\), respectively. None reached five. The triangular scan also eliminated all **140,154** lower-bidiagonal parameter choices tested.

At \(q=9\), exactly **471,849,325,920** ordered ternary bases had an unmarked length-15 witness, and **3,717,079,920** more had a length-14 witness. Tripling the counts gives length 45 for every lift of the first class, or length 42 plus the whole short atom for every lift of the second. Only **68,400** ternary bases missed both lengths; the unrestricted lift search was not exhaustive.

Even one of those exceptions gives a reproducible positive certificate. Modulo 9, take \(F=(e_5,e_4,e_3,e_2,\mathbf1)\) as columns and \(h=e_1\). Use neither mark, take counts \(x=(6,7,6,6,6)\) from \(I\) and \(y=(0,0,0,8,3)\) from \(F\), and include the whole short atom. The counts give 42 terms with \(x+Fy=(9,18,9,9,9)\); the short atom adds three terms and sum zero. Weighting all feasible count vectors by their indexed binomial multiplicities gave exactly
\[
N_{45}(S)=N_{40}(S)=6{,}481{,}919{,}941{,}894{,}864{,}896.
\]
This construction looks unpromising as a route to disproving Conjecture 1.1; the computation does not settle the conjecture.
