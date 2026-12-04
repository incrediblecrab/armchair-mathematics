REPORT:

**No counterexample. Every simple eight-move loop is ruled out**, even from dishonest reports and even if movers need only improve strictly rather than choose a best response. The exclusion holds for any number of items: it leaves the number and placement of unswapped items unrestricted. Together with the earlier short-period exclusions, this raises the minimum possible counterexample period to **10**. It supports Conjecture 3.15 but does not prove convergence.

The minimum-residual hypothesis holds for a direct reason. For an isolated label, let \(z\) be its higher endpoint in the opponent’s report. The residual set \(R\) at the first differing pick is fixed across uses of that label: no other swap moves either endpoint. If the two reports restricted to \(R\) do not otherwise change before the label is undone, the undo gives the mover exactly the negative of her earlier bundle gain. If a restricted order does change, an intervening swap must exchange two other items in \(R\). Both lie below \(z\) in both reports, so that swap’s residual is contained in \(R\setminus\{z\}\). Thus an isolated label cannot attain minimum residual size in a strictly profitable loop.

The exhaustive computation also checked layouts **without assuming the hypothesis**. Up to schedule symmetries, there were 98 simple \(2+6\) shapes and 53 simple \(4+4\) shapes. The counts below include layouts with eight distinct endpoints.

| Mover split | Marked layouts | Impossible turn parity | Opposite gains for the same mover | Survivors |
|---|---:|---:|---:|---:|
| \(2+6\) | 7,140,600 | 616,477 | 6,524,123 | 0 |
| \(4+4\) | 6,164,016 | 603,829 | 5,560,187 | 0 |

The cancellation test does **not** run RR after deleting spectators. Unswapped items cannot cross a block of positions connected by the scheduled cuts. When two moves have the same residual spectator set and the same restricted marked orders in reverse transition, their **full** residual reports also match in reverse: every spectator stays in the same position relative to each marked item. The mover therefore gets exactly opposite additive utility changes. Every layout not eliminated by parity contained such a pair.

As an independent check at \(m=12\), direct RR replay from 31 full report pairs found **79,752** rooted, unoriented simple eight-move closures in which every move changed the allocation. All 79,752 had opposite full-bundle gains for one mover, including all 21,648 in which every minimum-residual move had a shared endpoint. **None reached the full-menu or truthful-entry stage:** strict profitability alone was already impossible.
