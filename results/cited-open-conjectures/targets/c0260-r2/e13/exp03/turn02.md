REPORT:
Every admissible boundary on an 11- or 13-cycle extends. The exact computation leaves **zero uncovered boundaries** at both lengths, without prescribing alternation or a defect.

| Cycle length | Labeled boundaries with a past port | Witness words after symmetry reduction | Verified RUP additions proving exhaustion |
|---:|---:|---:|---:|
| 11 | 196,842,804 | 462 | 4,231 |
| 13 | 8,712,456,380 | 1,626 | 77,226 |

Every boundary can be rotated to put a past port at vertex 0 and its strong ban renamed to 2; the other bans can be named in order of first occurrence. For each witness word, the computation checked its conflicts against distances in the line graph and checked that every future port had an incident 1. An uncovered boundary would have to select at least one incompatible chord or port for **every** witness word. Both resulting formulas were proved unsatisfiable, and both proofs were checked by reverse unit propagation.

A failed long-cycle extension is therefore ruled out as a source of a counterexample at these two lengths. No failed boundary remained to test on the \(7+9+11+13\) family. This certifies the two extension cases, not the general subcubic conjecture.
