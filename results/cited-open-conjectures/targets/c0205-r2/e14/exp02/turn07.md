REPORT:

**No counterexample exists in either zero-excess pair** \((\ell,h)=(4,10)\) or \((5,11)\) at \(k=3,\ n=12,\ |X|=|Y|=6\). The search exhausted heavy forests both with and without a perfect matching.

| \((\ell,h)\) | Perfect matching in \(H\)? | Forest classes up to reversal | Internal-block pairs admitting a private cut for every heavy arc before adding \(F\) | Completions passing local expansion after adding \(F\) | All heavy arcs retain private cuts |
|---|---|---:|---:|---:|---:|
| \((4,10)\) | No | 185 | 0 | 0 | 0 |
| \((4,10)\) | Yes | 23 | 0 | 0 | 0 |
| \((5,11)\) | No | 92 | 5,862 | 2,366 | 0 |
| \((5,11)\) | Yes | 45 | 55 | 1,188 | 0 |

The cut test uses the paper’s definitions directly. For each two-vertex separator and each nonempty proper shore with no light exit, the mask consists of the possible heavy exits. A strong completion must hit every mask, and a heavy arc is critical exactly when it is the **unique** hit on some mask. In the diagonal-augmented matrix, the opposing shores have total size ten. Their disjointness is forced by the diagonal ones, so the test does not depend on choosing a particular internal perfect matching to identify the vertices.

For the 2,366 surviving unmatched \((5,11)\) instances, the literal minimal-hitting-set search found **zero** unmatched forests with the required margins. Direct reachability over all 79 deletions of at most two vertices agreed with the mask test: 2,240 original completions were strongly 3-connected. Of those, 1,364 had **zero** critical heavy arcs, 588 had **one**, and 288 had **two**; minimality required all eleven.

These two pairs are ruled out, not merely unpromising. Three order-12 pairs from the research log remain: \((3,10),(4,11),(3,11)\). The computation does not challenge the \(k=2\) theorem or settle the general \(k\ge3\) question.
