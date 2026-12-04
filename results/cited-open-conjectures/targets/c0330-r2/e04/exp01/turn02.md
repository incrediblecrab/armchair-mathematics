REPORT:

**No counterexample exists in the specified branch** \((s,k,n)=(4,3,12)\), \(\alpha(F)=6\), \(\Delta(F)\le5\), and \(25\le |E(F)|\le27\). The join benchmark is \(6+4\cdot8+4=42\) host edges. The closest case below that benchmark still has **17 missing edges** whose addition creates no copy.

| Complement edges | Configurations tested | Copy-free hosts | Max tight seven-sets | Max successful additions | Saturated |
|---:|---:|---:|---:|---:|---:|
| 25 | 2,174,023 | 2,173,499 | 4 | 8 | 0 |
| 26 | 367,005 | 366,954 | 2 | 4 | 0 |
| 27 | 27,493 | 27,493 | 2 | 4 | 0 |

The enumeration fixed an independent six-set \(I\), ranged over all compatible graphs on the other six vertices, and tested 89,533 symmetry-reduced cross-edge matrices. The table counts configurations, not isomorphism classes; its maxima are over copy-free hosts.

The test used all 792 seven-sets. Since \(K_4\vee P_3=K_7-e\), a host is copy-free exactly when every seven-set spans at least two complement edges. Adding a missing host edge then succeeds exactly when it belongs to a seven-set spanning **exactly two** complement edges. Saturation would therefore require at least \(13,13,14\) such tight sets in the three rows, versus the observed maxima of \(4,2,2\). This exhausts the proposed search, not the general conjecture.
