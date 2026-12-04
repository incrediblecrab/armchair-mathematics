REPORT:
**No counterexample exists at \(n=9\): the exhaustive computation gives \(g(C_9\oplus C_9)=17\).** This settles the tested case, not the conjecture for every \(n\).

If \(N\) counts nine-point zero sums, the twelve projection scores sum to \(72{,}930+81N\). Thus \(N=0\) requires a score at most \(6{,}077\). Of the \(19{,}120\) affine profile classes, exactly \(1{,}607\) met that cutoff. All were exhausted: compatible-score lower bounds excluded 884, a full zero-sum row excluded one, and a height-zero occupancy whose horizontal sums cover \(C_9\) excluded 721.

The sole remaining profile was \((4,3,3,2,0,0,0,2,3)\), with \(P=2{,}425\), \(Q=8{,}110\), and score \(5{,}605\). Branching on row choices reduced its \(96{,}786{,}192{,}384\) realizations to \(39{,}366\) requiring direct coefficient computation. On those sets, the other eleven scores needed to sum to \(67{,}325\) for \(N=0\); their actual minimum was \(75{,}344\). The minimum coefficient was therefore **99**, attained by 486 sets and independently checked on one by enumerating all \(24{,}310\) nine-subsets.

The global minimum at size 17 is **one**, not 99: \(C_9\times\{0\}\;\cup\;(C_9\setminus\{0\})\times\{1\}\) has only the full first row as a nine-point zero sum. Removing \((0,0)\) leaves a 16-set with none, giving the matching lower bound.
