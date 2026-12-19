REPORT:

**Neither action is a counterexample.** The exact derangement proportion increases from about \(0.482\) in dimension 6 to \(0.915\) in dimension 12. Both exceed \(89/325\).

| \(n\) | Degree of \(PSU_n(2)/Sp_n(2)\) | Derangements \(D\) | Exact \(D/|PSU_n(2)|\) |
|---:|---:|---:|---:|
| 6 | 6336 | 4430291040 | \(439513/912384\) |
| 12 | 14413986080539803648 | 2744108859697035035302646391416742320537600 | \(844189077714807767345873430134171/922837254767774329484512528957440\) |

**Counting certificate.** Write \(U=U_n(2)\), \(S=SU_n(2)\), and \(H=Sp_n(2)\). A lift fixes a projective coset exactly when it is \(S\)-conjugate into \(Z(S)H\). I enumerated the binary symplectic elementary-divisor types, formed all three scalar translates, and deduplicated their \(U\)-classes. In dimensions 6 and 12, respectively, **57 and 927** covered \(U\)-classes did not split in \(S\); **9 and 27** did split.

Only one of the three \(S\)-classes in each split type meets \(Z(S)H\). Indeed, all Jordan block sizes in a split type are divisible by 3. If \(g\in U\) conjugates two scalar-times-binary representatives, then \(g\) and its entrywise square \(\bar g\) conjugate the same binary unipotent parts. Thus \(g^{-1}\bar g\) centralizes one such part. Its determinant is 1 because each block size is divisible by 3; but its determinant is also \((\det g)^{-1}(\det g)^2=\det g\). Hence \(g\in S\). Counting one \(S\)-class per covered type gave lifted covered counts \(M=14299619040\) and \(766957895383870632508096374695685468979200\), respectively. The table uses \(D=(|S|-M)/3\).

**Independent degree-6336 check.** With the published character-table fusion unavailable offline, I computed the fusion directly on all 6336 cosets. The 30 stabilizer classes met 24 projective classes, covering exactly \(4766539680\) elements. Subtracting from \(|PSU_6(2)|=9196830720\) reproduces \(D=4430291040\) without the unitary splitting calculation. This rules out the proposed pair of actions, not a counterexample elsewhere.
