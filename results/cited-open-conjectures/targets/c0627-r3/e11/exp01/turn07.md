REPORT:

**The hypothesis holds.** Every specified 33-term cap sequence in \(C_3^6\) has at least **32,577** indexed zero-sum subsequences of length 21. Every specified 35-term cap sequence in \(C_3^7\) has at least **4,760**. Neither family can falsify Conjecture 1.1.

The exact split MacWilliams certificates give the following lower bounds on \(N_{21}\) when every affine hyperplane misses at least three indexed terms. Each sequence has length \(21+2r\); all nonsingleton sites are doubled.

| Ambient rank \(r\) | One singleton | Three singletons |
|---:|---:|---:|
| 4 | 34,015 | 32,577 |
| 5 | 72,475 | 56,756 |
| 6 | 134,938 | 55,061 |
| 7 | — | 4,760 |

These bounds count **indexed subsequences**, not just dual words: choosing one copy at each of \(i\) doubled sites gives \(2^i\) choices. The LP only proposed multipliers. Turn 6 rounded them to integers and verified the resulting inequalities over every allowed column profile. For the three-singleton cases in ranks 6 and 7, respectively, the exact inequalities were
\[
437400000\,N_{21}\ge24083255460204,\qquad
131220000000\,N_{21}\ge624500129535462.
\]

The hyperplane cases close by deletion. If at most two indexed terms lie outside a hyperplane, delete exactly two terms, including all outsiders. Delete a whole doubled site if there are no outsiders or the outsiders form a doubled site; delete both outside singletons if there are two; if there is just one outside singleton, also delete one copy of an inside doubled site. The remaining sequence lies in rank \(r-1\), has length \(21+2(r-1)\), and still has one or three singleton sites. Every indexed witness in it survives in the original sequence. The descent stops before rank 3: its two profiles would need 14 or 15 cap sites, but three parallel ternary planes hold at most 12. Indeed, five cap points in one plane would give ten pairs whose third points lie among four outsiders, each completing at most two pairs.

Taking the minimum over these branches gives the unconditional bounds above. The unrestricted integer-table solver timed out in full dimension; that timeout is **not** the certificate. The exact inequalities and hyperplane descent together exclude every *realizable* zero-witness table in the two requested families. The general conjecture remains unresolved.
