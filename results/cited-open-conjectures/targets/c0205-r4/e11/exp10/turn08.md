REPORT:

**No counterexample was certified.** For the specified sheet-zero head swap, 13 heavy-copy separator constraints were already jointly UNSAT over all \(2^{20}=1{,}048{,}576\) bounded sign assignments. With all 63 signs unrestricted, the search excluded the unswitched lift and all 1,841 head swaps between distinct sheet-zero tails. This rules out the entire tested one-switch tier, not just the proposed swap.

**The symmetric eight-switch tier remains unresolved.** Switching four distinct heavy/light pairs on both sheets leaves two base light arcs; they must have disjoint endpoints, or deleting their shared endpoint fiber destroys strong connectivity. The 11 eligible retained pairs gave 188,760 repair pairings. Of these, 8,668 admit no simple signing, and 88,204 more fail an exact individual heavy-edge separator test. The remaining 91,888 pass all nine individual tests, but potentially with different signs for each edge.

The final run’s claimed 180,088 rectangle exclusions are **not reliable**. Its path cache uses `!a[i]` to detect a used internal vertex. After flow augmentation, the split input vertex has a reverse residual arc to its predecessor, so `a[i]` can be nonzero even when its split edge is saturated. The cache can therefore reuse four bypasses without checking that their internal vertices lie in the forced rectangle. The correct test is `!(a[i] & B(i+14))`; it was not rerun.

Separate joint SAT checks excluded four of the 91,888 individual-test survivors, leaving **91,884 pairings without a verified joint decision**. No candidate produced both heavy-arc cuts and all 3,683 connectivity passes. The results are consistent with the \((k,k)\)-vertex conclusion but do not settle it.
