REPORT:
**No counterexample: the largest width was 181, exactly 150 short of the 331 needed.** The search covered all 1,024 flip masks omitting coordinate 11 for each priority order. Every omitted flip is the complement of a tested flip and has the same width.

| Priority order | Width range | Unique maximizing flip \(R\) omitting 11 | Rank attaining maximum | Matching size at maximum |
|---|---:|---|---:|---:|
| Increasing | 92–181 | \(\{2,4,6,8,10\}\) | 5 | 381 |
| Odds then evens | 92–171 | \(\{2,4,6,9\}\) | 5 | 391 |
| Outside in | 90–176 | \(\{2,4,6,8,10\}\) | 6 | 386 |

Each order retained exactly 562 masks. On every one of the 462 five-sets \(S\), exactly 31 traces occurred; after flipping, the missing trace is \(T(S)\mathbin{\triangle}(R\cap S)\). For every tested flip, a strict-inclusion matching of size \(m\) gave a cover by \(562-m\) chains, and a separately checked antichain of that same size certified the width. Thus allowing mixed ranks did not improve any of the three maxima.

The overall best antichain can be rebuilt as **all five-sets \(A\subseteq[11]\) for which \(A\mathbin{\triangle}\{2,4,6,8,10\}\) is a union of at most two intervals** in numerical order. It has 181 members and realizes all 16 traces on \(\{1,2,4,6\}\), so its VC-dimension is exactly four. These three templates are ruled out; the computation does not settle Conjecture 1.1.
