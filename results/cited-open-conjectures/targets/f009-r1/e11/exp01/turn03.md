REPORT:
No counterexample occurs in this family at any positive integer height \(H\). Exactly three hulls have a negative multiplicity in degree 2 or 3. All three have the same obstructing two-dimensional face. The proposed repair \(S=\operatorname{conv}(R\cup K(2,-2,0))\) passes the face test, but changes the target multiplicity from \(-H\) to \(+H\).

There are 13 distinct \(K\)-orbits outside \(R\) in the search box. After deduplicating hulls, the exact whole-stabilizer face checks, including \(P\), gave:

| Construction of \(S\) | Distinct hulls | Pass at every \(H\) | Pass only at even \(H\) | Never pass |
|---|---:|---:|---:|---:|
| \(R\) plus up to two orbits | 69 | 15 | 8 | 46 |
| Proposed repair plus up to two further orbits | 58 | 18 | 8 | 32 |
| Union | 76 | 18 | 8 | 50 |

For all 12 irreducibles, I computed the degree-2 and degree-3 multiplicities from exact fixed-point counts over the axial fibers. Each count uses \(2\lfloor Hf_m(y)\rfloor+1\) if the axial sign is positive and \(1\) if it is negative. The resulting integer floor sums were tested for all \(H\) using exact rational slope and remainder bounds; the largest residue modulus was 20. No degree-3 multiplicity was negative. For face-valid cases these two degrees suffice: the face hypothesis gives polynomiality by the fixed-face period bound in the research log, and degrees \(0,1,4\) are effective.

**The proposed repair.** At \(H=1\), the \(\tau\)-multiplicities on the actual lattice points of \(S+R,2R,S,R\) are respectively \((2,0,0,0)\). The two contributing \(K\)-orbits in \(S+R\) are represented by \((3,1,-3)\) and \((3,1,-1)\). Thus the correction is \(2\), giving \(\operatorname{mult}_{\lambda}(\varphi_2)=-1+2=1\). All 11 required face orbits pass at every height.

**Exact certificate for the three rejected negatives.** They are \(S=R\) and \(S=\operatorname{conv}(R\cup\{\pm(k,k,k)\})\) for \(k=2,3\). For all three, fix the axial sign \(e\), order the six \(K\)-classes by global sign \(+,-\) and then permutation type \(1,(12),(123)\), and put \(w=(1,-3,2,1,-3,2)\). Write \(N_m=\chi_{mP}\) and \(d_j=[t^j](1-t)\det(I-\rho t)\). The class-weighted fixed counts are:

| \(e\) | \(w\cdot N_2\) | \(w\cdot(d_1N_1)\) | \(w\cdot(d_2N_0)\) | \(w\cdot\varphi_2\) |
|---|---:|---:|---:|---:|
| \(+\) | 0 | \(-12(2H+1)\) | 12 | \(-24H\) |
| \(-\) | 0 | \(-12\) | 12 | 0 |

Taking the sum or difference of the final column and dividing by 24 gives \(\operatorname{mult}_{\tau}(\varphi_2)=\operatorname{mult}_{\lambda}(\varphi_2)=-H\). But \(y_1-y_3=2\) exposes the rectangle \(y_1=1,\ y_3=-1,\ |y_2|\le1,\ |x|\le H\). Its stabilizer contains axial negation and global negation composed with \((13)\). A simultaneous fixed point must have \(x=y_2=0\), contrary to the parity condition on \(L\). Thus none of the negatives refutes Corollary 7.10.
