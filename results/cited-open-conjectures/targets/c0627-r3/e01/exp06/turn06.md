REPORT:

**No counterexample was found.** At \(q=9,\ r=k=5\), a counterexample needs 85 terms with \(N_{45}=0\). For all 1,140 constant cap tuples \(A+B+C+D=17\), I computed the exact indexed count \(N_{45}\) as the degree-45 coefficient of the signed-edge transfer trace.

| Edge weights \(\gamma\) | Minimum \(N_{45}\) | Caps attaining it |
|---|---:|---|
| \((1,1,1,1,0)\) | 108,616,111,641,850,384 | \((0,4,0,13)\) |
| \((1,1,1,1,\lambda)\), each \(\lambda=1,\ldots,8\) | 177,637,034,638,638,575 | \((4,13,0,0)\) |
| \((-2,-2,-2,-2,2)\) | 177,637,034,638,638,575 | \((4,13,0,0)\) |

**Changing caps between sites did not produce a zero.** Exact transfer-support tests found \(N_{45}>0\) in all 129,960,000 two-block parameter settings. I also tested all 1,024,000,000 settings obtained from the ten edge patterns by independently choosing each site’s caps from the 40 permutations of \((0,1,8,8),(1,1,7,8),(0,0,4,13),(0,0,0,17)\). Requiring exactly nine selected terms per site missed witnesses in 408,248,554 settings; allowing five through thirteen still missed 243,588. Allowing all site lengths, while keeping the total exactly 45, missed **none**.

**Increasing rank cannot rescue the constant-cap construction at the tested exponents.** For every \(q\in\{3,5,7,9,11,13\}\), every constant cap tuple summing to \(2q-1\), every proposed twist, and every \(r=k\ge1\), there is a zero sum selecting exactly \(q\) terms per site. This was an all-rank check: Boolean powers of the ordinary transfer were followed until repetition, checking closure through the twisted edge at every distinct power. The constant-cap hypothesis is therefore ruled out at these exponents. The heterogeneous results also favor the conjecture, but do not establish it for arbitrary sequences.
