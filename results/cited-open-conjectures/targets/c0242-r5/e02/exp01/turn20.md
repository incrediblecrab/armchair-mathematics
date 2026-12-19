REPORT:

**No counterexample was found. The exact search exhausted all nonconstant profiles for \(n=8193,8194,8195,8196\), establishing \(\Delta(n)\le 3\) at each size.** The searches at \(8197\le n\le8204\) reached budget cutoffs; none of those sizes was exhausted. Combined with the paper’s reported verification through 8192, the least possible counterexample now has \(n\ge8197\).

The search normalized \(F(n)=0\) by complementation and tested the four moments \(M_j=\sum_k(-1)^k\binom nk k^jF(k)\), \(0\le j<4\). A nonempty support with four exact zeros would certify a counterexample. Modular tests were used only to **exclude** branches, never to certify a hit. The endpoint solver agreed with exhaustive enumeration for \(4\le n\le16\) and recovered the positive deficit-three control at \(n=15\), with selected weights \(\{5,6,9,10\}\).

| Child size | Decisive exclusion |
|---|---|
| 8193 | Every signed coefficient of an order-8190 difference is \(1\bmod8191\). Each of the four overlapping 8191-point windows must therefore contain either zero or 8191 ones, forcing a constant profile. |
| 8194 | In an independent rerun, the last possible first nonzero reflected pairs were \(784,785,786,2556\). For the first three, the 258,048 required left residues and 262,144 attainable right residues were disjoint modulo 7393. For pair 2556, the corresponding sets of 49,152 and 65,536 residues were disjoint modulo 5623. |
| 8195 | Only equal endpoints with a first deviation at pair 1 remained. Of 1,024 assignments on the ten endpoint weights tested by the primitive difference rows modulo 2 and 8191, only the all-zero and all-one assignments survived. Neither has that deviation. |
| 8196 | The endpoint tests forced six alternating reflected pairs. Searching from that pattern left only a first deviation at pair 188. On pairs 188–203, the 49,152 required left residues and 65,536 attainable right residues were disjoint modulo 7993, using both the raw moments and the primitive difference rows. |

**The lattice test is useful, but straightforward layer-by-layer branching does not scale here.** At \(n=8200\), it rejected 16,078 partial assignments that passed every coordinatewise gcd test. Yet at every attempted size, a run of 27 endpoint pairs allowed at least \(2^{54}\) distinct residuals past both lattice and coordinate bounds. Joining blocks of pairs rather than storing that entire frontier made the completed exclusions possible. The evidence supports the conjecture without settling it.
