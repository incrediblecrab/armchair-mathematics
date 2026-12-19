REPORT:

**No completion of either split survives the third deletion round.** For every finite \(P_6\)-free completion of the prescribed cycle with exclusive sizes \((5,2)\) or \((4,3)\), \(5\notin W_3(1,2,3)\). Thus there is no smallest surviving order in 19–32 or beyond. This rules out the proposed route from this position, not a counterexample from another position or split.

The exact enumeration used the fact that cycle vertices 0 and 4 already contribute one exclusive on each side. Every possible additional exclusive cycle mask touches \(\{0,4,5\}\), so its vertex belongs to the robber’s actual component \(H\). The five remaining exclusives have **756** possible mask multisets for \((5,2)\) and **1,176** for \((4,3)\). With cops restricted to the cycle, 744 and 1,143 multisets respectively cleared by round three. Naming one exclusive cleared another 12 and 23. All 10 remaining multisets cleared after branching on legal adjacencies; six terminal diagrams required additional presence/absence tests on nonexclusive masks. These tests allowed every robber transition compatible with the named graph and its two endpoints, even when different transitions might not coexist. Deletion in this relaxation therefore certifies deletion in the unrestricted game. No order or degree bound was needed.

**Concrete near miss:** For split \((5,2)\), the smallest first-round survivor found had 21 vertices. On vertices \(0,\ldots,20\), join \(i\) to each earlier vertex whose bit is set in entry \(i\):
```text
0,1,2,4,8,17,34,10,148,296,593,530,530,530,1190,30720,30720,99492,99492,99492,934481
```
It has \(|H|=12\), gateway masks touching zero-mask vertices \(\{18,36,38\}\), and **zero induced \(P_6\)**. Its exact root-row masks are \(1147936\to1049632\to0\): vertex 5 survives round one but not round two. At stability, **0 of 1,771** three-cop multiset rows are nonempty. This is not a counterexample; the evidence favors the conjecture.
