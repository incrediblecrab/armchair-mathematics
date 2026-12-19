REPORT:

**The pentagonal-sleeve hypothesis holds at every finite depth.** Every marked hub cap followed by any sequence of admissible sleeves, with arbitrary face markings and relative shifts, admits the required coloring. This rules out the entire family as a source of counterexamples to Conjecture 1.4, but does not settle the conjecture for other near-triangulations.

**Exact closure result.** All 32 cap markings passed. The frontier of inclusion-minimal sets of sufficient boundary profiles grew from 17 to 47 to 72, then stabilized. A separate audit checked all **72 × 25 × 1,024 = 1,843,200** transitions from the final frontier. Every image contained a frontier member. The frontier is rotation-closed, so the 25 rotation-normalized shapes cover every relative shift. Each member contains **5–16 finished ring patterns** up to color renaming.

**Why this certifies arbitrary depth.** A prefix realizes a set of profiles if it can realize each profile, possibly by different colorings, while satisfying every retired vertex. The computation used 61 sufficient profiles rather than claiming to enumerate every exact reachable signature. For each of the 51 ring words up to color renaming, there is a *finished* profile: all five vertices already see three colors. Each of the five proper three-color ring words also has two weaker profiles. At each position these demand either the two cyclic neighbors’ colors together with the unused fourth color, or just the cyclic neighbors’ colors. An already-satisfied vertex meets either demand.

For each transfer, the computation enumerated the outer ring colors, required rainbow corners **only on marked faces**, and assigned each guard the missing color. A touched corner then sees three colors. At every untouched retiring vertex, the union of the incoming demand and its sleeve-neighbor colors had to contain at least three colors, unless it was already satisfied. The outer masks were computed from actual sleeve neighbors and touched corners. Thus each reported output is attainable from its input; forgetting other signatures can lose witnesses but cannot create one. Every cap realizes a frontier member, every sleeve preserves that property, and every member contains a finished profile. This gives the induction without fixing port colors or requiring proper edges.

**Reproducible certificate.** The 72 members are the dihedral images of these 14 bitsets. Bits 0–50 index finished words in lexicographic order after renaming colors by first occurrence starting at 0. Bits 51–60 index the two weaker profiles, in the order described above, for each proper three-color word in the same lexicographic order.

```text
007b044001500000  01fb001001500000  057f800001fc0000  067a006001500000
075a84e001305080  155cccc801926480  157cc80001d80000  15f8080eda002400
15f9111001db0000  15fa808488005080  1ff8023000500000  1ff8028000b43000
1ff8028280003000  1ff8080280002400
```
