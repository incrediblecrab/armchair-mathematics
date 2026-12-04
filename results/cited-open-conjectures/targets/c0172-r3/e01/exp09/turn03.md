REPORT:

**No counterexample exists in the tested family.** For every \(n\ge3\) and \(p,q\ge1\) with \(p+q\ge3\), the ring \(W(n,p,q)\) admits the required coloring even when all hubs have color 3 and all path vertices use only colors 0, 1, 2. Here \(p,q\) count edges on the inner and outer paths between consecutive junctions; the sector hub sees both paths, and the central hub sees all inner paths.

The exact path tables had **9, 18, 36, 66, 93, 93, 93, 93** distinct records at lengths 1 through 8. The entire length-9 table equaled the length-5 table, so the deterministic recurrence repeats with period four thereafter. For each of the **63** admissible ordered pairs of path tables, the sector transfer found a closed walk at **every** length \(n\ge3\) that passed every junction and sector-hub test and supplied all three path colors to the central hub. This was an all-length check: every reachable-set orbit repeated with preperiod at most 4 and period at most 2.

As an independent check, explicit colorings passed the paper’s open-neighborhood test at all **183,876 vertex neighborhoods** in **1,848 rings**. The arc-sharing-wheel hypothesis is therefore ruled out as a source of counterexamples; the computation does not decide Conjecture 1.4 for other near-triangulations.
