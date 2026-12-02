REPORT:

**No counterexample exists in the proposed family.** All **72,427,446** combinations of an unordered pair of vertex-deletion orbit representatives and one of the six port matchings admit a \((1,1,2,3)\)-packing colouring. This includes identical fragments. The count is of constructions, not nonisomorphic assembled graphs.

| Base order | Connected bridgeless simple cubic bases | Vertex-deletion orbits |
|---:|---:|---:|
| 4 | 1 | 1 |
| 6 | 2 | 2 |
| 8 | 5 | 10 |
| 10 | 18 | 61 |
| 12 | 81 | 463 |
| 14 | 480 | 4,376 |
| **Total** | **587** | **4,913** |

The base census is exhaustive: every bridgeless cubic graph has a perfect matching, and the enumeration generated every possible complementary cycle factor and matching before isomorphism reduction. Across the 4,913 fragments, **6,885,590** labelled colourings yielded **4,842** distinct boundary types up to port permutation. Each type retained port adjacency and the set of joint profile triples; each triple came from a *single* colouring.

For each matched port and colour \(i\), the exact one-crossing test was \(p_i+1+q_i>s_i\). A conflict path of length at most three crossing twice must run from one port to another through their adjacent partners, so the test also rejected two \(D\)-coloured ports facing adjacent partners, on either side. Every matching retained a compatible pair. As an independent check, all six Petersen-fragment self-matchings also yielded full-graph SAT witnesses verified against graph distances.

The hypothesis is **ruled out through base order 14**. The resulting graphs have orders 6–26; the census does not cover all graphs of those orders or settle the general Petersen-exception question.
