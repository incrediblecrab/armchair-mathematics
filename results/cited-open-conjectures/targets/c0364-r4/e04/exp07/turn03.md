REPORT:

No counterexample exists in the specified family. Across all 34 parameter choices, 4,746 row-order/content cases, and 999,456 normalized gap vectors, exactly **22,303** had \(H(1)=3\). Every one satisfies \(H(M)=\binom{M+2}{2}\) for **all** \(M\ge1\), including 2,951 cases where every adjacent pair of rows overlaps. None followed the linear law.

The gap search was exhaustive: \(\max(0,a_{i+1}-a_i)\le g_i\le a_{i+1}\) suffices because a larger gap imposes no column constraint at any scale. Direct ballot-array enumeration gave \(H(2)=6\) in every base-three case. To rule out witnesses at higher scales, I checked the inequalities tight at all three base arrays. In every case, an exactly verified positive integer dependence among their normals forces those inequalities to remain equalities throughout the real fiber. A rank bound modulo 1009 leaves at most two free dimensions. For each pair of arrays, a further inequality is tight at that pair and strict at the third, so the fiber is exactly their triangle. It has no other lattice points and is therefore unimodular in its affine lattice. Thus every stretched array is a sum of base arrays: the proposed extra witness cannot occur.

One reproducible case with overlap at every interface is \(\lambda=(4,3,3,3,2,1,0)\), \(\mu=(4,3,2,2)\), \(\nu=(5,5,4,4,4,3,2)\). Its exhaustive base list, with rows separated by `/`, is:
```text
1/12/2/3/14/13/24
1/12/2/3/14/23/14
1/12/2/3/34/14/12
```

This rules out the backwards-gap hypothesis for the tested margins at every denominator; it supports but does not settle the general conjecture.
