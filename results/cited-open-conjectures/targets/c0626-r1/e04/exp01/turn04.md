REPORT:

No counterexample exists in \(G=C_2^3\oplus C_5^2\cong C_2\oplus C_{10}^2\). The exact minimum of the indexed count \(N_{20}\) over all length-39 sequences is **1**. This gives \(s_{20}(G)=39\) and \(\ell(G)=2=\lceil D(G)/10\rceil\).

Pairing equal binary labels gave the following exhaustive census, modulo affine symmetry of \(C_5^2\). Here \(P\) is the multiset of pair sums.

| Number of pairs | Profiles avoiding a ten-term zero sum | Of those, profiles missing an eight-term sum |
|---:|---:|---:|
| 16 | 101 | 24 |
| 17 | 18 | 0 |
| 18 | 0 | 0 |

Thus 18 or more pairs already supply a 20-term zero sum. With 17 pairs, two of the ten pairwise XORs of the five singleton labels coincide, giving four distinct singletons with XOR zero. Eight complete pairs can cancel their \(C_5^2\) sum. The same argument eliminates the 77 nonexceptional profiles with 16 pairs.

For the remaining 24 profiles, the seven XOR-zero quadruples of the seven singletons have incidence determinant of absolute value 32. Their sums therefore determine the singleton assignment modulo five. The eight-term sumset missed one, two, or five values in 4, 13, or 7 profiles respectively, leaving exactly \(4+13\cdot2^7+7\cdot5^7=548{,}543\) assignments. In every profile one pair sum \(p\) occurred nine times. Breaking just **one** such pair sufficed: across all **109,708,600** choices of assignment, binary label, and oriented endpoints \(a,p-a\), none survived. In each case an endpoint, an odd singleton subset \(J\), and exactly \((19-|J|)/2\) other complete pairs gave a 20-term zero sum.

For sharpness, in the invariant-factor basis set \(T=e_1e_2^9e_3^9\). Indexed DP gave \(N_{20}(0^{19}T)=0\) at length 38 and \(N_{20}(0^{20}T)=1\) at length 39. It also gave \(N_{10}(0^9T(e_1+e_2+e_3))=0\) at length 29, ruling out \(\ell=1\). For \(k\ge3\), any 41 terms yield at least 17 binary pairs; Kemnitz’s theorem supplies five pair sums totaling zero. Peeling those ten terms and inducting gives \(s_{10k}(G)=10k+19\) for every \(k\ge2\). This settles the tested group, not the general conjecture.
