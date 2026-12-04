REPORT:

**All 111,869 canonical profiles passed.** For every profile, the audit found a two-state controller whose replay is winning on every represented Adam-won arena. There was no coverage discrepancy, failed replay, or candidate counterexample. The result supports \(\mathrm{mem}(G)\le 2\) for the stated four-color acyclic case; it does not address cyclic arenas.

Two independent enumerations agreed on all **105 occurrence orders**, every canonical profile key, and all **1,006,821 gap closures** (nine per profile). The key convention matters: restricting each colored entry set to masks formed from colors occurring before that entry gives 111,869 keys; retaining impossible prefix masks gives 8,291,026. The canonical key-and-gap fingerprint was `cbba29c2182f5b1f9580cef2854216eaaa9b06ce5f640643b8344407cf8e68df`.

| Replayed certificate | Profiles |
|---|---:|
| Ordinary masks, update determined by colored occurrence and input bit | 107,511 |
| Ordinary masks, edge-specific update table | 291 |
| Dominating masks, with successor domination checked | 4,067 |
| **Unmatched canonical keys** | **0** |

Replay started at the empty mask and bit 0. Across profiles it reached **10,075,735 live triples** and checked **210,988,275 transitions**, including **48,111,599 same-gap transitions**. Each edge and input bit had one fixed output bit across all actual histories. The witness covered every possible Eve successor and left a legal move for every represented Adam vertex. No reachable mask was full; a history was retired only when a still-missing color had no later occurrence.

The check does not bound the number of uncolored vertices: union/intersection closure covers their possible winning sets, and fixed-point replay covers arbitrarily many same-gap moves. The certificate-class split differs from the earlier report, but the classes can overlap; coverage was checked by removing each certified **key**, not by matching totals. Turn 7 regenerates the three binary certificate streams `ordinary`, `edge-tables`, and `dom`; using a persistent output directory instead of `TemporaryDirectory()` retains them for replay.
