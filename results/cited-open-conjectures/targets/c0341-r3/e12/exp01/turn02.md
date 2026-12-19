REPORT:

**No counterexample. The shortest-cycle weighting hypothesis is ruled out for every requested stratum, not just the sampled profiles.** The exact optimum is \(z=1\), below the strict thresholds \(9/7\) for the icosahedron and \(11/9\) for the prism.

I enumerated every length-\(g\) cycle and every admissible terminal mask on 48 icosahedral profiles with 5–8 unit edges, the additional seed R, and 72 prism profiles with 0–5 unit edges. Every profile had a **single mask attaining one defect on every shortest odd cycle simultaneously**. With mass one per cycle, expanding the mask gave these exact checks:

| Profile | Tight cycles | Common masks | First mask | \(W\) | \(A\) |
|---|---:|---:|---:|---:|---:|
| I | 66 | 14 | 1165 | 594 | 264 |
| J | 72 | 17 | 534 | 648 | 288 |
| R | 91 | 10 | 694 | 819 | 364 |
| Prism \(q\) | 43 | 29 | 2 | 473 | 215 |

**Why the result covers unsampled profiles.** Let a planar subdivision of odd girth \(g\) have \(s\) cycles of length \(g\) and \(t<2g\) unit branches. Give each expanded edge cost twice the number of length-\(g\) cycles containing it, plus one if it is a unit branch. By Lemma 1 of the paper, there is an odd-cycle edge cover \(B\) of integer cost at most
\[
\left\lfloor(2gs+t)/g\right\rfloor\le 2s+1.
\]
Every one of the \(s\) cycles must be hit. Hitting any twice would cost at least \(2s+2\). Thus \(B\) hits each exactly once and contains at most one unit edge.

Two-color \(G-B\), reversing the colors if necessary so the possible unit edge in \(B\) does not have bits \(11\). The terminal mask is admissible. On each length-\(g\) cycle, all edges except its unique edge in \(B\) alternate; since \(g\) is odd, that edge is monochromatic. Hence exactly one branch has a parity defect. Private branch interiors can realize that defect with one \(00\) edge and no \(11\) edge. The resulting independent set takes exactly \((g-1)/2\) vertices on **every** length-\(g\) cycle, the most possible.

Consequently every nonzero mixture of these cycle weights has exactly \(W/A=2g/(g-1)\): \(9/4<7/3\) or \(11/5<9/4\). The condition \(t<2g\) covers all 5–8-unit icosahedral profiles and even the entire \(k=4\) paired prism core, which has only 21 possible unit branches. This excludes the proposed certificate class there; it does not exclude other vertex weights or prove Conjecture 1.
