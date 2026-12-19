REPORT:
**No counterexample exists in the tested family.** All 263,055 symmetry-distinct layouts admit a distribution on independent sets in which every vertex is selected with probability at least \(25/66=3/8+1/264\). Thus every layout satisfies \(\chi_f(G)\le 66/25<8/3\), and hence \(\alpha(G)\ge 25n/66>3n/8\).

The certificate uses one distribution for all 2,085,136 labeled layouts. In edge order \(01,01,23,23,02,03,12,13\), choose uniformly from the orientation masks `52, 56, 93, 94, 102, 105, 149, 154, 161, 162, 199, 203`. Bit \(i\), starting with the low bit, selects the lower-numbered endpoint of edge \(i\) if zero and the higher if one. Only the selected endpoint’s port is available. At each patch, every two-port subset is available in exactly two of the twelve orientations, so each has probability \(1/6\), regardless of how the patch is rotated or reflected.

For each patch, the local LP assigned mass \(1/6\) among independent sets for each available pair, forbidding use of the other two ports. Rational primal distributions and matching local upper bounds gave these **exact optimal minimum inclusion probabilities under that availability law**:

| Parent | Delete \(O_0,O_1\) | Delete \(O_0,J_0\) | Delete \(J_0,J_2\) |
|---|---:|---:|---:|
| Ring \(L=8\) | \(7/18\) | \(8/21\) | \(7/18\) |
| Ring \(L=12\) | \(17/44\) | \(25/66\) | \(7/18\) |
| Ring \(L=16\) | \(7/18\) | \(7/18\) | \(7/18\) |

The cube with adjacent vertices deleted gives \(7/18\). Sampling each patch conditional on its available pair produces a global independent set: no external edge has both ports available. The \(L=12\) spoke deletion is therefore the bottleneck for this certificate, not necessarily for the actual fractional chromatic number of any layout. The proposed construction is ruled out as a source of counterexamples; the general conjecture is not settled by this test.
