REPORT:
**No counterexample.** Across all 2,567 admissible pairs \(5\le b\le24\), \(b\le c\le240\), \(3\mid bc\), the scan tested 212,663 ranks \(k=6j\) with \(c<k\le d=bc/3\). One pair, \((b,c)=(5,6)\), had no such rank. At every tested rank, the coefficient difference rose strictly: no ties and no drops.

The scan computed \(B=[q^k]\prod_{i=1}^{b}(1-q^{c+i})/\prod_{i=2}^{b}(1-q^i)\) by exact integer expansion through degree \(d\). The three-row gain is \(j+1\), since \(k\le d\) and \(2u+3v=6j\) has exactly \(j+1\) nonnegative solutions.

The **smallest gain difference was \(4\)** at \((a,b,c,d,k)=(3,6,6,12,12)\). From rank 11 to 12, \(G(6,6)\) rose from \(32\) to \(39\), while \(G(3,12)\) rose from \(16\) to \(19\); their difference rose from \(16\) to \(20\). Among the 158,285 tested ranks with \(k>2c\), the smallest margin was \(54-5=49\), at \((3,8,9,24,24)\). This rules out the proposed failure throughout the search window and supports, but does not independently prove, the cited theorem.
