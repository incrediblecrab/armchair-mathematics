REPORT:

**The ninth-column hypothesis is false.** The exact computation excluded all 255 previously unresolved sign patterns. Every three-agent instance with at most nine arrivals has a recipient map that is exact TPROP1 at every prefix, with no bound on utility magnitudes.

I checked all 382 nonconstant common-sign patterns up to swapping the first two arrivals, which is valid because prefix one always passes. For each row and magnitude ordering, I computed ownership masks guaranteed to satisfy \(D\le 3R\) at every prefix. The test is exact on an order cone: its nested \(0\)-\(1\) indicator rows generate the cone, and at each fixed mask and prefix the same largest eligible item realizes the repair throughout the cone.

For **330 patterns**, every triple of row menus contained three masks partitioning the nine items. The remaining **52 patterns** left **462 unordered menu triples** without such a guaranteed partition. For each residual triple, disjoint passing masks from two rows force complementary masks for the third: a counterexample would require *all* those complements to fail, possibly at different prefixes. **212 exact linear-arithmetic UNSAT checks** excluded all 462 triples. Failure was encoded strictly as \(D>3r\) for every eligible repair \(r\), including zero; equality counted as fair.

The constant-sign cases are covered by the paper. The sign reduction in the research log extends the exclusion to arbitrary within-column signs, and padding with zeros covers shorter sequences. Thus a three-agent counterexample would need **at least ten arrivals**. This does not settle longer sequences, \(n\ge4\), or polynomial-time computability.
