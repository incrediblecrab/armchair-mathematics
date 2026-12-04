REPORT:

**No counterexample was found.** For \(n=9,15,21,25\), the exact search ruled out **every** set of \(n-1\) inverse pairs and one unpaired point, without any progression restriction. For \(n=27\), the unrestricted search ruled out the nonprimitive-only case and completed 508 of 7,314 symmetry classes of four-pair seeds; that result is partial.

The test is exact: \(z=0\) gives a zero sum with \((n-1)/2\) whole pairs. For \(z\ne0\), adjoining \(\{\pm z\}\) as a final pair creates an odd-support zero signing exactly when \(0\in O\) or \(-z\in E\) for the original core. An odd signing avoiding \(z\) uses at most \(n-2\) points; one using its pair can be negated to use \(z\). Either can be padded to exactly \(n\) points with unused whole pairs. Conversely, stripping whole pairs from an \(n\)-point zero sum gives such a signing.

The obstruction failed at the **extension step**. At \(n=9\), exactly 2,916 of 76,904,685 unrestricted eight-pair cores had \(0\notin O\). For 2,592 of them, \(E=C_9^2\); for the other 324, the residues missing from \(E\) were **exactly the 16 points already in the core**. Neither case leaves an admissible \(z\).

Across \(n=9,15,21,27,33,45\), the horizontal, tilted, and order-\(n/3\) coset searches tested 3,611,688 valid progression parameter tuples. Exactly 4,583 had \(0\notin O\), and every one satisfied \(C_n^2\setminus E=\pm P\). The inverse-pair hypothesis therefore looks unpromising: it can obstruct an odd zero signing, but in every tested case that obstruction disappears upon adding any new point. This supports the conjecture without proving it for arbitrary sets.
