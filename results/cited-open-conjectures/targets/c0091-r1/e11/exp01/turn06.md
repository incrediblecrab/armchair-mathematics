REPORT:

Every finite rung sequence between the 21 shores closes with at most four colours, including sequences using all six tracks. This holds for all \(21^2\cdot 720=317{,}520\) choices of shores and relative port order. **The hypothesis is confirmed: this family contains no counterexample.** Question 4.1 remains open outside the family.

On the 124,432 simultaneous-palette row orbits, each of the 15 perfect-matching cylinders contained 52,490 orbits. Every cylinder intersected every reversed right-shore order; the smallest intersection contained 1,985 orbits. None of the initial shore tables contained a whole cylinder, so that test alone did not settle the hypothesis.

The all-length certificate used boundary signatures. At each port a signature fixes the inside colour and records the one other forbidden exterior colour. The two remaining exterior colours are both legal, independently across ports. A fixed-point computation retained signatures that could close immediately **and** had a retained successor under each of the 15 rungs. This certified 181,440 endpoint choices directly and another 77,760 by word reversal.

For the remaining 58,320 choices, I propagated *bad* signature sets backwards: a signature is bad for a rung followed by a suffix exactly when **every** legal successor is bad for that suffix. The search saturated after expanding 451 tables and testing all 6,765 outgoing transitions. Of these, 4,464 gave an empty bad set, 1,623 gave a subset of a port-permuted seed, 230 gave a subset of an earlier table, and 448 added a table to the three seeds. All 202,950 closure checks passed. Inclusion is preserved by every backward transition, so depth three was the deepest table needed—not a search cutoff.
