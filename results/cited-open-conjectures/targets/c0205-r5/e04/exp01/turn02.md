REPORT:
The marked heavy path with gateway positions 5 and 8 is **excluded**. Across all 200 forward matchings and 116,861,472 degree-compatible labeled completions, the maximum heavy-arc witness mask was zero: not even one of the 11 heavy arcs had a candidate private cut.

Each side had 7,644 degree-compatible half-assignments across its ten matched pairs. For each assignment I scanned all 63 nonempty shores, testing for a boundary of size three and a heavy arc that alone reached its head from the shore. I used the reverse digraph for incoming shores. Every mask on both sides was `0x000`, so no completion advanced to the 67 connectivity tests.

The shore restriction loses no strong counterexample: if \(P\) meets \(X\) and \(Q\) meets \(Y\), three internally disjoint paths between such endpoints must use the two forward arcs and the gateway separately. None can use a heavy arc, and at least one avoids the two separator vertices. Thus a heavy arc cannot be the unique \(P\to Q\) crossing.

Consequently, in **any strongly 3-connected completion** of this marked path, all 11 heavy arcs are individually dispensable. This rules out the specified family, not the general \(k\ge3\) analogue.
