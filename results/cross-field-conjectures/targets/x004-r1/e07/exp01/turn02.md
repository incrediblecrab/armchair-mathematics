REPORT:
**No counterexample: all 336 sampled ring instances had acyclic truth-reachable pair-flip graphs.** The search covered 722 bid profiles and 445 directed edges. No prefix reached a loop, so none required a joint utility or best-response check.

| Pairs \(k\) | Items | Truths tested | Reachable profiles | Retained edges | Longest path | Nontrivial SCCs |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 12 | 256 | 573 | 370 | 5 | 0 |
| 7 | 14 | 64 | 107 | 46 | 4 | 0 |
| 8 | 16 | 16 | 42 | 29 | 4 | 0 |

The proposed two-lap propagation stalled after **at most two flips** from truth, across every starting pair and both directions. The graph did retain 17 edges that undid an earlier pair flip, but none returned to an earlier full bid profile.

The exclusion is exact for these samples: a strictly profitable flip must increase at least one true top-\(h\) count, since its gain is a positive-gap-weighted sum of those count changes. Enforcing fixed utilities and comparing against *all* adjacent swaps can therefore only remove edges. The ring mechanism looks unpromising on this evidence, but unsampled rings and executions using between-pair swaps remain open; this does not prove Conjecture 3.15.
