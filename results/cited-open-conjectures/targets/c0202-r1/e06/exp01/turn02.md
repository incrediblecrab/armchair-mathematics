REPORT:
The sparse-fork hypothesis is ruled out for weights 3 and 5 at lengths 53, 59, and 61. For **every one of the 238,109 source necklaces**, the least forward one-flip neighbor had first-occurrence rank exactly \(F(a)=a+1\).

| Length | Weight-3 sources | Weight-5 sources | Distinct \(F(a)\) | Duplicate buckets |
|---:|---:|---:|---:|---:|
| 53 | 442 | 54,145 | 54,587 | 0 |
| 59 | 551 | 84,854 | 85,405 | 0 |
| 61 | 590 | 97,527 | 98,117 | 0 |

For each layer, I enumerated all words ending in 1, minimized their inverse-BRGC ranks over all rotations, and deduplicated. The source count matched \(\binom{n}{w}/n\) in each case. For each source rank \(a\), I flipped each bit of \(g(a)\), minimized each resulting rank over all rotations, and took the least minimum greater than \(a\).

The unit gap certifies more than injectivity: no rank can intervene, so \(g(a+1)\) **is** the next first-occurrence word and differs from \(g(a)\) in one bit. Thus every tested outgoing step satisfies even the displayed-word conjecture. This does not decide the conjecture for other weights or lengths.
