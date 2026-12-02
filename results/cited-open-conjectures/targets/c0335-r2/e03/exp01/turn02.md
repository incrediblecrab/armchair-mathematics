REPORT:

**No counterexample occurs in the proposed family for \(6\le m\le13\).** All 9,521 nonisomorphic rivals have strictly larger distance spectral radius than the consecutively filled tree \(C\). The smallest gap occurs at \(m=6\) and lies in \([1.531699833,\,1.531699834]\).

For each \(m\), let \(g_m=\min_T[\rho(T)-\rho(C)]\) over the proposed family. The last column gives an exact rational enclosure: \(b\le g_m\le b+10^{-9}\).

| \(m\) | \(n\) | Nonisomorphic rivals | \(b\) |
|---:|---:|---:|---:|
| 6 | 18 | 13 | 1.531699833 |
| 7 | 21 | 27 | 1.563044695 |
| 8 | 24 | 66 | 2.866809317 |
| 9 | 27 | 153 | 1.776910823 |
| 10 | 30 | 377 | 1.738157518 |
| 11 | 33 | 914 | 2.705585962 |
| 12 | 36 | 2,281 | 1.850424183 |
| 13 | 39 | 5,690 | 1.800916682 |

**Certificate.** Cutting the marked edge gives an unordered pair of rooted trees, which identifies isomorphic markings exactly. The edge-cut Rayleigh bound \(2\sum_e s_e(n-s_e)/n\) ruled out all but 15 rivals against \(C\). To certify the *minimum* gap, a rival was skipped only when that bound exceeded an already computed rival upper bound. For the 67 rivals refined this way, and for each \(C\), the minimum and maximum coordinate ratios \((Dx)_i/x_i\), with \(x=D^{80}\mathbf1\), enclosed \(\rho\) using integer arithmetic. These bounds also isolated a unique closest rival at every \(m\).

The closest rival overall has core edges \(01,02,03,04,15\), with \(15\) marked. Attach one leaf to vertex \(1\), three each to \(2,3,4\), and two to \(5\). Even this tree loses by more than \(1.53\). The gaps do not shrink monotonically: replacing the degree-\(4\), degree-\(2\) pair by adjacent degree-\(3\) vertices is ruled out throughout the tested range, not for all orders.
