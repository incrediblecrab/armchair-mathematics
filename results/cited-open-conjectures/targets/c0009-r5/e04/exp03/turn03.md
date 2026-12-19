REPORT:

No counterexample exists in the proposed family at \((10,3)\). Among all **4,231,347** length-22 ternary words starting with 0 and having at most seven runs, the exact minimum longest red alternating path, taking the maximum over both orientations, is **11**. Avoidance requires at most 9.

Exactly 3,501,933 words had ten or more occurrences of one symbol and therefore a red 10-clique. For the remaining 729,414 words, interval DP found a unique minimizer: the six-run word \(0^4 2^2 0^5 1^5 2^2 1^4\). Its longest red path has 11 vertices in **each** orientation; every seven-run word surviving the clique filter scored at least 12. Rechecking discarded words whose symbol counts allowed a score of 11 or less found no score of 10. In total, 2,404 normalized words attained 11.

For the six-run minimizer, an independent check of all 646,646 ten-subsets found **107 red copies in the stated orientation and 107 in reflection**. One red path, in traversal order, is \((0,16,1,10,2,9,3,8,6,7)\). All 1,540 triples were checked; none was blue. This rules out the seven-run search family, not a counterexample from another coloring, and does not establish the conjectured Ramsey number of 22.
