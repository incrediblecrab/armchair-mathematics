REPORT:
**No counterexample.** All 377 tested sites had positive iterates through depth 12, and every site entered \(q\le 3/8\) by depth 9. None can be negative in a first failing iterate. This rules out the proposed threshold-and-shoulder search in these bands, not elsewhere in the three rows.

| \(n\) | Tested \(k\) | First depth with \(q_k\le 3/8\) | Unique band maximizer |
|---:|:---|:---|:---|
| 1281 | 638–755 | Depth 8: all 118 sites | \(k=753\) at every depth |
| 1282 | 639–755 | Depth 8: all 117 sites | \(k=753\) at depths 0–3; \(754\) at 4–12 |
| 1568 | 782–923 | Depth 8: 4 sites; depth 9: remaining 138 | \(k=921\) at every depth |

At the tuned site \((1568,783)\), the exact certificate is
\[
374579614493419\ \le\ 10^{15}q_8(783)\ <\ 374579614493420.
\]
Thus the second-row threshold site was already below \(3/8\) while the shoulder maximum was still above it.

For \(a=L^jP_n\), the table records the certified integer \(\lfloor 10^{15}\max_k(a_{k-1}a_{k+1}/a_k^2)\rfloor\) over each tested band.

| Depth \(j\) | \(n=1281\) | \(n=1282\) | \(n=1568\) |
|---:|---:|---:|---:|
| 0 | 995451925266719 | 995455473088045 | 996284105872848 |
| 1 | 990929557459042 | 990936608234049 | 992585371060106 |
| 2 | 981946345378699 | 981960306685428 | 985229035144647 |
| 3 | 964223467429324 | 964250874129078 | 970679504859318 |
| 4 | 929731519904259 | 929784363038465 | 942221834498468 |
| 5 | 864404919831792 | 864503179314025 | 887784893362541 |
| 6 | 747199380711283 | 747369260192309 | 788164521552696 |
| 7 | 558309350040147 | 558563245808527 | 621205169726285 |
| 8 | 311710493351613 | 311994062886459 | 385896879634229 |
| 9 | 97163691433429 | 97340555425479 | 148916702393321 |
| 10 | 9440794928896 | 9475195774269 | 22176209187398 |
| 11 | 89128628948 | 89779355206 | 491784397271 |
| 12 | 7943912 | 8060332 | 241851896 |

The padded inputs were exact occupation sums minus exhaustive squared hook-length dimensions, with 61,053, 48,297, and 48,297 shapes subtracted respectively. Applying \(L\) with outward-rounded integer bounds certified the signs, floors, and unique maximizers. The all-depth exclusion is local: once \(q_k\le 3/8\), while the row remains nonnegative its next ratio is at most \([q_k/(1-q_k)]^2\le 9/25<3/8\). The evidence favors Conjecture 1.2 without certifying any new whole row.
