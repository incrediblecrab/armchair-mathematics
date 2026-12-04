REPORT:
All three multigraphs are excluded: **every ordering of their 34 edge occurrences contains a blue \(\mathrm{AP}_5\)**. No red \(\mathrm{MC}_9\) cuts were needed.

The first swap gives the same six-occurrence certificate in every graph. Label the occurrences \(01,12,23,02,21,13\), where \(12\) and \(21\) are distinct parallel occurrences. Among these six, only the pairs \(\{01,23\}\) and \(\{02,13\}\) are red.

For each of the \(6!=720\) orders, I tested all six increasing five-tuples \(a<b<c<d<e\), counting one copy exactly when \(ae,eb,bd,dc\) were blue. For copy counts \(0,1,2,3,4,5,6\), the numbers of orders were respectively **\(0,176,80,176,128,32,128\)**. Interleaving the other 28 occurrences cannot destroy a copy on these six.

The full graphs had 87, 89, and 91 blue pairs, respectively. All passed the edge-count filter, but all failed on the same local obstruction. This rules out the three proposed constructions, not other colourings at \(N=34\); Conjecture 4.13 is not refuted.
