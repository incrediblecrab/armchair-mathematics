REPORT:

No counterexample was found. The repeated-gap test excludes a win in every unit square class for all **9,649 tested step–target pairs**. Neither family produced even five squares in a joined window.

| Step family | Target | Exact result |
|---|---|---|
| \(q=120120prs\), distinct primes \(17\le p<r<s\le97\) | 13 squares at \(N=57\), against 12 | Of 969 steps, 774 had no join, 193 had a joined-window maximum of 3, and 2 had a maximum of 4. The 228 joins covered 11,824 windows counted with multiplicity. |
| \(q=24p_1p_2p_3p_4\), distinct primes in \([31,61]\) | \(m\) squares at \(N=b_m\), against exactly \(m-1\), for \(5\le m\le128\) | Across 70 steps and 8,680 step–target pairs, only 6 distinct joins occurred. They covered 1,084,448 target-specific windows counted with multiplicity; none contained more than 4 squares. |

The misses are exhaustive for those targets: if no gap \(h\le H\) repeats, the \(m-1\) consecutive index gaps sum to at least \((H+1)(m-1-H/2)>N-1\). Every winning window must therefore contain a join, and factoring \(hq\) enumerated both occurrences without restricting the unit square class. The observed maximum of 4 applies **only to joined windows**.

The second family is also ruled out for \(m>128\). Each unit square class has 128 roots per period, so the index span of \(m\) squares is at least \(q\lfloor(m-1)/128\rfloor^2\ge q(m/256)^2>b_m\), using \(q\ge48{,}531{,}864\). Thus none of those 70 primitive steps can win at any \(N\ge6\). The first family is ruled out at \(N=57\) only. These results favor the conjecture but do not prove it.
