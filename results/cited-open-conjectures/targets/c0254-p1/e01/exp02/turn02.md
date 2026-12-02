REPORT:
**All 768 tested layouts admit an exact 2-bisection.** For each \(k\in\{3,5,7\}\) and each tree shape (caterpillar or shallowest-leaf splitting), all 128 layouts achieved \(|B|=|W|\). Every SAT coloring was checked by computing the connected components of both induced color classes. No layout required imbalance two, and none failed the quasi-bisection condition.

One explicit certificate is the \(k=3\), seed-0 caterpillar. Join vertex 1 to 2, 3, and 4; join each even \(v=4,6,\ldots,26\) to \(v+1\) and \(v+2\). Add the pentagons \((2,11,13,19,25)\), \((3,7,17,21,27)\), and \((5,9,15,23,28)\), closing each cyclically. Take \(B=\{2,3,4,5,7,8,10,13,14,18,21,23,24,26\}\) and color the rest white. The split is \(14:14\). The only black edges are \(3\!-\!7,4\!-\!5,8\!-\!10,24\!-\!26\); the only white edges are \(9\!-\!15,16\!-\!17,19\!-\!25,20\!-\!22\). Both lists are matchings.

**The interlacing hypothesis looks unpromising:** increasing the number of odd leaf circuits from three to seven never forced even a nonzero imbalance in these samples. This rules out the tested layouts as counterexamples, not the entire family, and does not settle Conjecture 1.2.
