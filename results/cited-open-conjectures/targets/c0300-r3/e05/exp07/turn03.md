REPORT:

No counterexample. Every cyclic-word graph tested has exactly \(\chi_f=5/2\): its optimal minimum vertex inclusion probability is \(2/5\), above \(3/8\) by \(1/40\). The two-sheet lift search produced no planar graph other than the known control.

**Lifts.** Of all 256 signings normalized to zero on the outer path and spokes, exactly one was planar: mask \(193\), which exchanges sheets on \(a_6a_0\), \(b_5b_0\), and \(b_6b_1\). It gives \(GP(14,2)\), skipped as requested.

**Cyclic words.** The 2,002 labeled words form 79 dihedral orbits. All representatives were verified planar, cubic, and triangle-free. Of these, 46 had \(\alpha=12\) and 33 had \(\alpha=13\). The fractional optimum did not vary. For every representative, an integer-multiplicity distribution on independent sets was checked to cover each vertex with frequency at least \(2/5\). The matching certificate is the same for every word: give weight one to each of the five inner \(L\)-vertices and zero elsewhere. They induce \(C_5\), so the total weight is \(5\) and the exact maximum independent-set weight is \(2\). Thus \(3w(V)-8\alpha_w=-1\), not a strict violation.

For an explicit certificate on \(L^5R^9\), label the inner vertices in word order by \(0,1,2,3,4\mid 0,1,2,3,4,0,1,0,4\), and give each outer vertex its spoke partner’s label plus one modulo five. Every edge joins consecutive labels modulo five. Choose \(j\) uniformly modulo five and take all vertices labeled \(j\) or \(j+2\): the set is independent and every vertex is selected with probability exactly \(2/5\).

These two seed families are exhausted as sources of a counterexample. The result supports, but does not prove, the conjectured fractional extension.
