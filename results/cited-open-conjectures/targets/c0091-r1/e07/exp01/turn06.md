REPORT:

**No counterexample was found. The hypothesis is ruled out at frontier width five, for every graph order.** The exact search reached a fixed point: 2,891 retained representatives, 57,669 oriented four-colour tables, and 7,642 closure transitions with an unrestricted witness. Every such closure also admitted four colours. Expanding the last representatives, at order 20, produced no new state; order 20 was not a cutoff.

The pruning preserves the counterexample test. For the same partition of ports by inside endpoint and the same unrestricted colour pattern on both ends, every continuation preserves inclusion of the four-colour tables. Thus, if a continuation emptied the larger table while preserving the witness, it would also empty the retained smaller table.

**Width six was only partially settled.** A *rung* adds two adjacent vertices, each consuming one of two selected old ports and leaving one new port. Allowing arbitrarily many width-six rungs, but at most one per excursion from width four back to width four or less, reached a fixed point at 9,121 representatives. All 23,192 witness-bearing closure transitions admitted four colours. The general width-six search completed order 16 and stopped during order 17 at its memory budget; it did **not** saturate.

Consecutive rungs therefore remain the unexcluded width-six case. In 216,608 additional capped-excursion closure trials, 216,597 admitted four colours. The other 11 failed exhaustive canonical colour branching **even with an unrestricted palette**. None is a counterexample. The evidence is negative for this mechanism, not a proof of Question 4.1.
