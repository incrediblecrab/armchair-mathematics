REPORT:
The paired-core hypothesis is ruled out for every \(h\ge1\). Every choice of the fifteen exceptional terms gives \(N_m(S)>0\) at length \(2m-1\). This family therefore supplies no counterexample; the general conjecture remains undecided.

Only exceptional subsets \(J\) of sizes 7, 8, and 9 were needed. Write \(W=\sum_{j\in J}w_j\bmod 8\) and \(d=\mathrm{wt}(\bigoplus_{j\in J}v_j)\). Each row guarantees a completion:

| \(\lvert J\rvert\) | \(d\bmod 2\) | Sufficient \(W\) |
|---:|---:|---|
| 7 | 1 | \(0,7\) |
| 8 | 0 | \(0\) |
| 9 | 1 | \(0,1\) |

Indeed, \(c=(m-|J|-d)/2\) lies in \([0,r-d]\) in each row: for the odd sizes, odd \(d\) implies \(d\le r-1\). The attainable core weights are all integers from \(c\) through \(c+d\). For sizes 7, 8, and 9 these intervals contain, respectively, \(\{r/2,r/2+1\}\), \(\{r/2\}\), and \(\{r/2-1,r/2\}\). Since \(r/2=8h\), the listed exceptional weights can all be canceled.

For the exact search, set \(b_j=\mathrm{wt}(v_j)\bmod2\), so \(d\bmod2=\bigoplus_{j\in J}b_j\). For each subset with a listed size and weight, avoiding its row imposes the binary equation \(\bigoplus_{j\in J}b_j=1-(|J|\bmod2)\). Gaussian elimination with inconsistent-prefix pruning covered **all \(\binom{22}{7}=170{,}544\) sorted cyclic-weight tables**. There were 134 consistent sorted prefixes at length 13, 33 at length 14, and **none at length 15**. Thus every weight table forces a completing subset regardless of the binary tags.
