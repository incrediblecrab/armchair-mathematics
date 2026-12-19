REPORT: No counterexample through top length 40. In ordinary affine \(G_2\) with \(J=\varnothing\), exactly **5,300** corank-six pairs \((x,w)\) had a positive corank-four vertex above \(x\) but no positive corank-three vertex above it. **All 5,300 had \(q_w(x)>0\)**: the proposed mechanism fails at the start, before checking its neighbors.

| Maximum \(\ell(w)\) | Tops | Corank-six pairs | Zero starts | Positive corank four, none at three | Of these, zero starts |
|---:|---:|---:|---:|---:|---:|
| 20 | 505 | 9,238 | 2,871 | 1,067 | 0 |
| 30 | 1,117 | 36,526 | 11,752 | 2,965 | 0 |
| 40 | 1,969 | 89,763 | 30,831 | 5,300 | 0 |

The unrestricted lookup test also passed. Of the 30,831 zero starts, **293** had positive defect somewhere above them: 261 had exactly two positive upward reflection neighbors, and 32 had exactly four. Stars were computed by reversing all single-letter deletions, including nonreduced products; reachability was computed separately along covers.

The corank-four parity check agreed in every applicable case: among positive \((z,w)\) at corank four with no positive corank-three vertex above \(z\), 767 had \((q_w(z),[t]P_{z,w})=(2,1)\) and 36 had \((4,2)\). The evidence favors lookup in this search range; it does not settle larger tops.
