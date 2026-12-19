REPORT:

**No counterexample.** With either 12 or 13 rim neighbors at the side-B hub, all **1,752,636** admissible ordered core pairs passed for every allowed marking: **1,006,531,328** labeled marked instances. The full family has 593,281,831,440 admissible marked instances and was not exhausted. The evidence favors the conjecture on this family, but the two-seam construction does produce a genuine conflict when the seam colors are fixed.

In 189,555 fixed-trace tests across 500 sampled marked pairs, 1,782 traces allowed each seam to pass separately but not both together. Another 59 allowed both seams together, and allowed the hole center separately, but not all three together. Five of those allowed **every pair** of tests.

**Reconstructible example of the three-way conflict.** Start each half as a wheel with hub `13` and cyclic rim `(0,1,2,3,4,10,9,8,7,6,5,11,12)`. On A delete the spokes to `1,4,9,12`; on B delete the spoke to `9`. For each deleted spoke, join its endpoint’s two rim neighbors. Identify vertices `0,…,9` by label, add four to B’s private labels, and cone `(4,10,9,14)` to vertex `18`. Using **local** labels, tip A’s faces `(3,4,10),(3,10,13)` and B’s faces `(0,12,13),(5,11,13),(8,9,10),(8,10,13)`, numbering the tips `19,…,24` in that order. This simple disk has 25 vertices, 66 edges, 42 triangular bounded faces, and outer cycle `(0,12,11,5,15,16)`.

Fix colors `0012330313` on vertices `0,…,9`. With all other vertex demands enforced and tip colors unrestricted, the exact named-map counts are **248,832** for both seams only, **221,184** for the first seam and center only, **156,672** for the second seam and center only, and **zero** for all three. The zero has a short explanation: vertex `1` and B’s marked face `(5,11,13)` force B’s hub to color `2`. Vertices `2` and `6` then force A’s hub to `1`. The marked faces force both private copies of `10` to `0`, so the center sees only `{0,3}`.

**The fixed trace is essential:** freeing it gives **283,254,031,296** valid named maps on this same graph. One is `2132322020100311100000000` in vertex order `0,…,24`.
