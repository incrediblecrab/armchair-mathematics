REPORT:

**The twelve-block hypothesis holds.** Every 85-term sequence in \(C_9^5\) representable by twelve constant blocks of at most eight terms has \(F(45,0)\ge1\), even when block labels repeat. Thus a counterexample at \(k=5\) must satisfy \(\sum_g\lceil m_g/8\rceil\ge13\), where \(m_g\) is the multiplicity of \(g\).

The exact enumeration found **1,932** affine-permutation classes of nine core labels, including repetitions and deficient ranks. Of these, 401 doubled cores lacked a 15-sum. Testing the exact sumsets \(A_{12},\ldots,A_{15}\) left 255,776 normalized 15-sum-free extensions; only **504**, from eight cores, also lacked two disjoint 3-sums. These filters certify a 45-sum: a ternary 15-sum lifts directly, while two disjoint ternary 3-sums lift to two disjoint 9-sums and invoke the stated sieve.

Restoring all whole triples left only cases with 21 or 22 triples. Across **1,092,702 marked capacity cases** before deduplication, the first high-digit test certified all but 648. Those reduced to 324 cases after sorting the two added active labels. **All 324 passed** the exact capacity test, each with a witness supported on at most four low-digit coordinates. The omitted block’s label was not needed.

The certificate is independent of the unknown high digits. For a tagged kernel word \(b\), let \(H_b\) be the ternary sums \(\sum_i y_i r_i\) attainable with usages \(b_i+3y_i\) within capacity and totaling exactly 45, where \(r_i=g_i\bmod3\). Write \(b'=(-b)\bmod3\) in digits \(0,1,2\). The test verified
\[
H_b\ \cup\ \left(-\sum_{i:b_i\ne0}r_i-H_{b'}\right)=C_3^5.
\]
The two required high-digit targets sum to \(-\sum_{i:b_i\ne0}r_i\), so this coverage guarantees a legal 45-term zero sum for **every** lift. No counterexample survives in this family; the general conjecture remains undecided.
