REPORT:

No counterexample: for both specified targets, every vertically rotation-invariant \(B\)-translate-intersecting family is strictly smaller than a star. The exact invariant maximum was determined at \(n=39\); at \(n=35\), the certified upper bound suffices to rule out a counterexample.

| \(n\) | Self-compatible signature orbits | Attained size | Certified upper bound | Star size \(2^{n-|B|}\) |
|---:|---:|---:|---:|---:|
| 35 | 6,215,042 | 369,098,752 | 792,357,022 | 2,147,483,648 |
| 39 | 36,434,126 | 2,952,790,016 | 2,952,790,016 | 17,179,869,184 |

**Certificate for ruling out excess.** Write \(R(S)=\{t:B+t\subseteq S\}\). I counted signatures by pinning the witnesses at \(0\) and \(e=(0,1)\), then processing each remaining point: including it preserves the shift mask; omitting it clears exactly the shifts whose translate uses that point. Equal masks have their integer multiplicities added. Every self-compatible signature has a vertical unit pair, so pinning loses none up to translation. For any translation-invariant total, the exact correction factor for a pinned signature is \(n/|R\cap(R+e)|\).

For each self-compatible \(R\), form a graph on the horizontal positions: \(i,j\) are adjacent when \(R+(i,0)\) meets \(R+(j,d)\) for **every** vertical phase \(d\). The horizontal translates of any one set that enter an invariant family must form a clique. Averaging the exact clique number over horizontal translates, with the signature multiplicities above, gave upper bounds of **792,357,022** at \(35\) and **3,990,193,833** at \(39\). Both already exclude a strict excess.

**What attains the reported sizes.** Fix horizontal witness coordinate \(0\) and take all \(S\) containing strictly more than half of the translates \(B+(0,d)\). Two such phase sets necessarily meet. At \(35\), exactly 11 of the \(2^{10}\) assignments on the two relevant fibres qualify, giving \(11\cdot2^{25}\). Allowing witnesses in any fixed two or three horizontal columns did not improve this: exact weighted-clique searches gave the same maximum for all three pair types and all five triple types. The full seven-column optimum remains undetermined.

At \(39\), each pair of phases at a fixed column requires 9 points, and all three require 12. Thus the majority family has exactly \(3\cdot2^{30}-2\cdot2^{27}=2,952,790,016\) members. If a family uses a two-witness signature, its rotations force every member into this majority family. Otherwise, the layer with at least four witnesses has horizontal-clique bound 2,705,442,758. If each column is doubled in at most two selected mixed three-witness orbits, the compatible three-witness layer adds at most 107,978,425. If one column is doubled in at least three such orbits, the majority pool loses its 562,389,861 exact-two-witness members; each of the four nonmajority phase patterns forces outsider witnesses covering at least 12 points. This bounds that branch by \(2,952,790,016-562,389,861+4\cdot2^{27}=2,927,271,067\), also below the attained size.

The proposed rotation-invariant search is therefore ruled out for these two targets. It does not rule out non-invariant families or settle the general conjecture.
