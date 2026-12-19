REPORT:
**The one-vertex-too-high hypothesis is ruled out at both parameter pairs.** Explicit avoiding colourings certify \(R_{\rm ord}(\mathrm{MC}_5,\mathrm{AP}_6)\ge 23\) and \(R_{\rm ord}(\mathrm{MC}_4,\mathrm{AP}_8)\ge 25\). These lower bounds match the conjectured values; they do not prove equality.

To reconstruct each colouring, list the pairs \(1\le i<j\le N\) in lexicographic order, starting at index 0. Edge \(t\) is red if bit \(t\) of the mask is 1 (bit 0 is least significant), and blue otherwise.

| \((k,\ell,N)\) | Red-edge mask | Red \(\mathrm{MC}_k\) / tuples checked | Blue \(\mathrm{AP}_\ell\) / tuples checked |
|---|---|---:|---:|
| \((5,6,22)\) | `0x154e3c507c7f0fc1fe1ff8ff83ff87ff82fffd7ffefffa0bfff1fff40` | 0 / 26,334 | 0 / 74,613 |
| \((4,8,24)\) | `0x334cb8b85c1f03f03f81fe07fc0ffc0ffe023fffffe011fff19ff808fff87bfc00` | 0 / 10,626 | 0 / 735,471 |

The counts come from exhaustive enumeration of increasing tuples, independent of the SAT search. The cycle check included the closing edge; the path check used only the stated alternating rank order, not its reflection. Neither instance yields a counterexample.
