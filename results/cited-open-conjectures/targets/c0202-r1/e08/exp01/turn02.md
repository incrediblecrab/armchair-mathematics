REPORT:

**No counterexample in 165,948 occupied splits.** I enumerated all 55,447 primitive root pairs with \(p\le20\) and \(r\equiv1\pmod4\). At each of \(n=47,53,59\), exactly 55,316 splits had both children occupied, 24 had only the left child occupied, and 107 had neither. At every occupied split, the independently computed endpoints satisfied \(a+b=2C-1\). Their displayed Gray words therefore differed in exactly one bit, establishing adjacency in \(Q_n\) without rotation.

The endpoint search used exact rank-prefix feasibility: it required the chosen word prefix to occur at the start and excluded any smaller prefix at every cyclic position, including across the seam. Greedy extension then gave the greatest left rank and least right rank. The feasibility test matched direct rotation enumeration on all 32,738 rank prefixes through \(n=13\).

**Tied longest zero runs did not break reflection.** At each length, 16,643 occupied splits had a tie in at least one root, including 11,864 with ties in both. The largest tied-run gap occurred at \(n=59,\ p=5,\ r=9\), with roots \(01101,01111\). At \(C=180143985094819840\), the consecutive ranks were \(a=174332888801438554\) and \(b=185955081388201125\). Despite the 11,622,192,586,762,570 interior ranks, \(g(a)\) and \(g(b)\) differ only in position 4 from the left.

This hypothesis is exhausted for the requested parameters. The evidence favors the conjecture on these cuts; it does not settle other splits or lengths.
