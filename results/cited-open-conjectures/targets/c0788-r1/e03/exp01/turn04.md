REPORT:
**No 21-point counterexample exists in \(C_{10}^2\). The exhaustive search gives \(g(C_{10}^2)=21\).** Exact subset-count DP gave \(D_{10}(0)=0\) for the 20-point set \(C_{10}\times\{0,1\}\), establishing the matching lower bound.

All 120 sorted parity-fiber size profiles were covered. In 41 profiles, a single fiber already forced a ten-point zero sum. Translation-independent sumset bounds excluded another 71. The remaining eight profiles yielded 971 normalized, oriented shape tuples; pair-sum cardinalities excluded 826 regardless of translation.

For each of the last 145 tuples, the search fixed \(t_0=0\) and checked all \(25^3\) relative placements. For **every one of the 2,265,625 placements**, it found counts \(j_i\) totaling ten, all even or all odd, with
\[
-\sum_i j_it_i\ \in\ \sum_i\Sigma_{j_i}(A_i),
\]
where \(A_i\) are the untranslated fiber shapes. The parity condition makes the sum zero in \(\mathbb F_2^2\); the mask membership makes it zero in \(\mathbb F_5^2\) using distinct points. The most persistent profile was \((5,5,5,6)\), accounting for 76 of the final 145 tuples, but none survived translation. No profiles remain unresolved at \(n=10\); this does not settle the conjecture for all \(n\).
