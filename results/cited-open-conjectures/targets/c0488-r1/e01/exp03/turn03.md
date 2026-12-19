REPORT:

**No counterexample survived the determinantal residual test.** I computed the Eagon–Northcott Hilbert series for all 175 sorted degree profiles at each of \(d=3,4\), set \(r=4+n-h_Y(3d-5)\), and evaluated \(H'_{r-3}(d,4)\) by enumerating the filtered tuples in decreasing lexicographic order.

| \(d\) | Profiles with \(n<d^4\) and \(r\) in range | Profiles with \(d^4-n>H'_{r-3}\) | Surviving hits |
|---|---:|---:|---:|
| 3 | 25 | 1 | 0 |
| 4 | 69 | 0 | 0 |

The sole apparent hit was \(t=2,\ a=(0,1),\ b=(1,1,1,1,3)\). It gives \(n=61,\ h_Y(4)=44,\ r=21\): the predicted residual has \(20\) points against \(H'_{18}(3,4)=18\). **But no four cubics in \(I(Y)\) cut out a finite intersection.** Every minor involving the fifth column has degree five, so all cubics lie in the maximal-minor ideal of the first four columns. That \(2\times4\) ideal has height at most three, hence its projective zero locus has dimension at least one.

For the original nine-cubic target, the maximum deficiency at \(n\le35\) was **four**, already short of the required five before any height check. For quartics, even the closest positive-deficiency profile fell short by one: \(n=229,\ h_Y(7)=185,\ r=48\), giving \(27\) residual points against \(H'_{45}(4,4)=28\). No profile warranted specialization. This rules out the proposed strict residual-count test for this family, not the conjecture.
