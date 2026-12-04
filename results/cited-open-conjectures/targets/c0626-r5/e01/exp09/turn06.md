REPORT:

**No counterexample.** Every sequence in the proposed six-fiber family has \(N_{5q}(S)>0\) for \(q=8,16,32\), exhaustively over capacities and kernel labels. All 18,000 sampled instances at \(q=64\) also had a \(5q\)-term zero sum. The length tested is exactly the conjectured threshold: \(D(C_q^5)=5q-4\), so \(\lceil D/q\rceil=5\) and \(5q+D-1=10q-5\).

| \(q\) | Coverage | Exact result |
|---|---|---|
| 8 | 2,404,656 normalized fiber multisets, each with 10 sign partitions and 8 kernel offsets | \(t=0\) or \(t=4\) sufficed in every case. |
| 16 | 4,002,655 deficit/order multisets; 2,047,000 signed refinements after pruning | No failures for any kernel offset. |
| 32 | All 462 order multisets, subdivided by capacities and labels | No failures after 1,124,151 option-tree splits. |
| 64 | 18,000 samples; not exhaustive | 17,149 succeeded at \(t=0\); 39 first succeeded at additive order 16. |

The exact test used the six omission profiles at \(t=0\) and the fifteen choices of two raised counts at \(t\ne0\). For each count vector \(x\), it tested whether zero is attainable modulo \(q\) as \(\sum_i[\alpha_i x_i+(\beta_i-\alpha_i)y_i]\), with integer \(\max(0,x_i-a_i)\le y_i\le\min(x_i,b_i)\). A hit certifies an indexed subsequence, not merely a quotient zero sum.

This construction is ruled out at the first three exponents and looks unpromising at the fourth. The evidence supports the predicted threshold **within this family**; it does not settle the conjecture for arbitrary sequences or groups.
