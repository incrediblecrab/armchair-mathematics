REPORT:

**No counterexample.** The bare-edge/ear reduction is exact for each fixed face marking on a minimum-degree-three deletion core. All **18,249,574** single-vertex deletions of 4-connected sphere triangulations of parent orders 16–18 passed for every bounded-face marking and every independent rim attachment in the tested polygon family.

The fixed-endpoint computation regenerated all **515 profiles**. Among 1,440 passing local ear contexts, 456 admitted one normalized tip color and 984 admitted both; none admitted zero. For each of the 514 nonbare profiles, all 24 ordered triples of distinct endpoint and tip colors passed: **12,336 joint demands, zero failures**. Thus a normalized ear can be replaced while keeping the core coloring and supplying its tip color to **both** endpoints simultaneously. The reverse implication holds because an unmarked ear is itself an allowed polygon.

| Parent order | Deletions | Nonrim cover | Proper witness after cover | Remaining deletions certified by joint search | Unresolved |
|---:|---:|---:|---:|---:|---:|
| 16 | 494,816 | 363,349 | 108,233 | 23,234 | 0 |
| 17 | 2,693,276 | 2,000,868 | 587,646 | 104,762 | 0 |
| 18 | 15,061,482 | 11,296,596 | 3,274,423 | 490,463 | 0 |

For the **618,459** remaining deletions, the search covered intervals of untouched sets jointly over markings and ear subsets. Each witness gave three old neighbor colors to every potentially untouched vertex and made rainbow every potentially marked face and the old triangle behind every potentially selected ear. Its missing fourth color then works for the center or tip. This certifies all \(2^{2n-4}\) marking/ear choices per deletion at parent order \(n\), without a 2-SAT fallback.

The reduction is confirmed, but these attachments are ruled out as a source of counterexamples at the tested orders. The general conjecture remains open.
