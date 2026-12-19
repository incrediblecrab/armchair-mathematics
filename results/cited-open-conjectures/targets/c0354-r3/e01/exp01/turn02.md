REPORT:

The five-bit switch gives **no counterexample** at \((n,p,q)=(29,2,2)\). Enumerating all 328 increasing, 2-intersecting trace families by their minimal masks and evaluating all \(328^2=107{,}584\) ordered pairs gave a maximum of **83,877,152**. The best disjoint product has the same size, so the exact excess is **0**.

All 30 maximizing ordered pairs use disjoint two-element generators. One witness has sole minimal masks \(H:3=\{1,2\}\) and \(J:12=\{3,4\}\). With trace coordinates \(1,\ldots,5\), this requires at least eight ones on \(\{1,2\}\cup\{6,\ldots,17\}\) and at least eight zeros on \(\{3,4\}\cup\{18,\ldots,29\}\), leaving coordinate 5 free. Its size is \(2\,T(14,8)^2=2\cdot6476^2\). Checking all \(32^2\) ordered trace pairs, including equal traces, gave exact minima of **2 common ones and 2 common zeros**.

When the supports of \(H\) and \(J\) overlap, the best size is **82,186,760**, below the benchmark by **1,690,392**. Thus sharing a coordinate between the switches strictly loses here; this rules out the tested construction, not counterexamples to the general conjecture.
