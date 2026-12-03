REPORT:

No counterexample was found. The six-parallel/six-transverse pair test guarantees a 14-point zero sum for **205 of the 270** sorted parity-fiber size profiles at \(n=14\). It is a useful filter, but it can fail in all eight directions.

An explicit failure is \(A=(C_{14}\times\{0,1\})\cup\{(0,2)\}\). Before adding \((0,2)\), each parity fiber lies on one horizontal \(\mathbb F_7\)-line. Thus the horizontal direction allows at most one transverse pair, and every other direction allows at most one parallel pair. Nevertheless, exact descending-cardinality DP gives **\(D_{14}(0)=91\)**. This count can also be checked directly: neither full row sums to zero, so a zero sum must use \((0,2)\), twelve points on row 1, and one on row 0. Each of the \(\binom{14}{2}=91\) choices of omitted row-1 points determines exactly one row-0 point.

Among 8,320 targeted sets from the 65 remaining profiles, 910 failed the pair test in all eight directions; **all 910 had \(D_{14}(0)>0\)**. The search also excluded all 159,524,164,800 distinct 29-sets supported on five seven-point fiber-lines parallel to a fixed direction. A separate search scored 5,230,440 one-point replacements of 1,080 sets that failed the pair test, counted with multiplicity; the smallest exact count was again 91.

The evidence favors \(g(C_{14}^2)=29\). The unrestricted upper bound remains unproved by this experiment.
