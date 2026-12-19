REPORT:
No counterexample was found. The two-basis-atom construction is ruled out for **every** basis change in \(C_2\oplus C_4^3\), \(C_2\oplus C_8^3\), and \(C_4\oplus C_8^5\). The tested opposite-flag family is also ruled out in \(C_2\oplus C_4^3\).

In both proposed families, with \(r\) long coordinates, \(D=1+\sum_i(d_i-1)=rq-1\). Thus the conjectured threshold is exactly the tested sequence length \(2D\), and a counterexample requires \(N_{rq}=0\). For two basis atoms, each target subsequence corresponds uniquely to removing \(X\) from the first atom and inserting \(Y\) from the second with \(\sigma(X)=\sigma(Y)\) and \(|Y|=|X|+1\).

| Group | Exact result for basis pairs |
|---|---|
| \(C_2\oplus C_4^3\) | Across all 5,505,024 ordered automorphisms, the minimum indexed \(N_{12}\) was **1,290**, attained 18 times. One minimizing matrix has rows \((1,0,0,0),(2,1,0,1),(2,0,1,1),(0,0,0,3)\); its columns give the second basis. Direct indexed subset counting also gave 1,290. |
| \(C_2\oplus C_8^3\) | \(N_{24}>0\) for every automorphism. All lifts of all 28 unordered long-coordinate parity bases admitted a target subsequence. |
| \(C_4\oplus C_8^5\) | \(N_{40}>0\) for every automorphism. Exact SAT tests covered all 2,666,496 pairs of an unordered long-coordinate parity basis and a short-row parity form. Fixing the second effective short digit to zero covered all but 40; allowing it to be two covered those as well. |

For the opposite flags at \(q=4\), each ordinary layer had three terms in \(e_i+\langle e_j:j<i\rangle\), with the long-coordinate order reversed in the second flag. Each flag had a cap \((1,c)\) and a term closing its sum to zero. Of 266,342,400 ordered ordinary-profile pairs, only 1,152 lacked a twelve-term zero sum using ordinary terms alone. **Every one of those 1,152** had one using both or neither special term from each flag, independently of the caps. Hence none of the 1,090,938,470,400 capped profile pairs had \(N_{12}=0\).

For larger dyadic exponents, selecting long terms in multiples of \(q/4\) certified positivity for every lift of 19 of 28 unordered parity bases in the first family (\(q\ge8\)), and 81,768 of 83,328 in the second (\(q\ge16\)). The remaining bases are unresolved, not counterexamples. This construction looks unpromising; the results are consistent with the conjecture but do not prove it.
