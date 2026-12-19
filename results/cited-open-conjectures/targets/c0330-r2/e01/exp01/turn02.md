REPORT:
**No counterexample exists for \(k\in\{4,5\}\) and \(n=s+k+1\), for any \(s\ge4\).** The exhaustive search gives
\[
\operatorname{sat}(s+5,K_s\vee P_4)=\binom{s+5}{2}-6,\qquad
\operatorname{sat}(s+6,K_s\vee P_5)=\binom{s+6}{2}-10.
\]
This rules out the hypothesis, not counterexamples at other parameters.

Direct enumeration under the missing-edge definition gave \(\operatorname{sat}(5,P_4)=4\) and \(\operatorname{sat}(6,P_5)=5\). Thus a counterexample needs at least 7 or 11 complement edges, respectively. A *successful addition* below is a missing host edge whose addition creates the required ordinary subgraph. Saturation requires all \(m\) additions to succeed.

| \(k\) | Complement edges \(m\) | Distinct generated masks | Copy-free hosts | Most successful additions in one copy-free host | Saturated hits |
|---:|---:|---:|---:|---:|---:|
| 4 | 7 | 894 | 654 | 6 of 7 | 0 |
| 4 | 8 | 229 | 229 | 4 of 8 | 0 |
| 5 | 11 | 3,918 | 3,622 | 8 of 11 | 0 |
| 5 | 12 | 563 | 563 | 4 of 12 | 0 |

**Why the search is exhaustive.** Write \(F=\overline G\). For each \(ab\in E(F)\), a successful addition has an omitted vertex \(z\notin\{a,b\}\), and every edge of \(F-ab-z\) must fit in \(\overline{P_k}\). Testing an incident edge at each nonisolated vertex gives \(\Delta(F)\le(k-2)+2=k\). Hence \(m\le |E(\overline{P_k})|+1+k\), which is 8 or 12. The search generated every subgraph of \(\overline{P_k}\), restored \(ab\) with zero, one, or two new endpoints, then attached \(z\) with at most \(k\) neighbors, allowing new leaves. This covers every candidate up to relabeling using at most \(2k+3\) nonisolated vertices.

For the base host and after each addition, the exact copy test tried each omitted vertex and checked whether the remaining complement edges embed in \(\overline{P_k}\). Extra isolated complement vertices do not change this test: if omitting an isolate works, omitting any vertex works. The finite search therefore covers unbounded \(s\). The paper’s join upper bound attains the two displayed values.
