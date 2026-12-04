REPORT:

**No counterexample: neither proposed family in \(C_3^7\) can miss a 15-term zero sum after the final term is appended.** Here \(D=15\), so the conjectured threshold is \(k_0=5\), and a counterexample at \(k=5\) needs length \(15+D-1=29\).

| 28-term core family | Exact result |
|---|---|
| Cyclic bands with nonconstant row-sign pairs | Of 16,380 patterns, 8,701 were invertible. Every invertible core already contained a 15-term zero sum; the minimum indexed count was **9,352**. |
| Oppositely signed, distinct \(K_{4,4}\) spanning trees | All **16,773,120** ordered pairs already contained a 15-term zero sum. The minimum indexed count was **7,376**. |
| Oppositely signed, identical trees | All 4,096 cores missed length 15, but none had a length-14 hole. Across the 2,187 targets \(h\), the indexed counts \(C_{14}(h)\) ranged from **12,489 to 73,392**. |

For a core with bases \(I,-M\), the count \(C_{15}(0)\) was computed by enumerating all \(y\in\{0,1,2\}^7\), setting \(x=[My]_3\), and summing \(\prod_i\binom2{x_i}\binom2{y_i}\) whenever \(\sum_i(x_i+y_i)=15\). The identical-tree case also has a direct certificate: for each basis vector \(v_i\), taking two terms from \(v_i,v_i,-v_i,-v_i\) realizes any of \(0,v_i,-v_i\). Doing this in all seven directions realizes every target in exactly 14 terms.

Thus every appended term \(-h\) gives \(N_{15}=C_{15}(0)+C_{14}(h)>0\). This rules out the tested construction, not a counterexample elsewhere.
