REPORT:

**The projective \(F_4\) hypothesis is ruled out.** For the empty deletion mask and for **each of the 190 permitted two-point deletion masks**, zero real charts survive the test that every ordinary secant has a parallel companion. In fact, every valid chart has a direction \(u\) with \(m_S(u)=|S|-1\): **23** without deletions and **21** with two deletions. This excludes the family, not a counterexample elsewhere to Question 1.1.

**Exhaustion of the charts.** The 24 rays determine 72 two-point, 32 three-point, and 18 four-point secants. On each of the three prescribed ordinary lines \(\langle e_1,b\rangle\), the nonendpoint intersections with other secants are exactly \([r e_1+b]\) for \(r\in\{-2,-1,1,2\}\). I computed these by setting the \(3\times3\) minors of \((r e_1+b,v,w)\) to zero for each other secant \(\langle v,w\rangle\). Thus the only possible infinity planes have covectors
\[
h=(2,-r-s+t,-r+s-t,r-s-t),\qquad r,s,t\in\{-2,-1,1,2\}.
\]
These are 64 distinct planes. Outside this list, at least one prescribed secant has no parallel companion. A normal perpendicular to it but not to any other secant direction gives exactly one equal pair of dot products, hence \(m_S(u)=|S|-1\).

**Counts by deletion mask.** Let \(D=\{[e_2-e_3],[e_2-e_4],[e_3-e_4]\}\). For every permitted mask \(M\), exactly \(12+6|M\cap D|\) charts avoid all retained rays and give each of the **three prescribed** secants a retained companion. Requiring even line counts in those three directions eliminates all 12 undeleted charts. For the two-deletion masks it leaves 288 chart–mask pairs:

| Charts passing three-direction parity for a mask | 0 | 2 | 3 | 4 | 10 | 12 |
|---|---:|---:|---:|---:|---:|---:|
| Number of two-deletion masks | 108 | 27 | 30 | 18 | 6 | 1 |

**Exact certificate that none survives globally.** Up to signed coordinate permutations, only the three chart types below put at least 22 rays in the affine chart. For each representative I counted the rational values
\[
\frac{u\cdot(p_2,p_3,p_4)}{h\cdot p}
\]
on all rays with \(h\cdot p\ne0\). In **every row**, \(u=(2,-3,3)\) has exactly one equal pair, \(e_1\) and \(e_3+e_4\). Each additional normal listed also has exactly one equal pair:

| \(h\) | Ray at infinity | Additional \(u\): its sole equal pair |
|---|---|---|
| \((3,2,1,1)\) | \(e_3-e_4\) | \((2,-5,-1)\): \(e_4,\ e_2+e_3\) |
| \((5,2,1,1)\) | \(e_3-e_4\) | \((1,2,5)\): \(e_3,\ e_2+e_4\) |
| \((5,3,2,1)\) | none | \((3,-2,-4)\): \(e_2,\ e_1-e_4\); \((1,-5,3)\): \(e_2-e_4,\ (1,-1,-1,-1)\) |

The equal pairs in each row are **disjoint**. In the first two rows one deletion must remove the ray at infinity, so the remaining deletion cannot break both pairs. In the last row two deletions cannot break all three. An intact pair therefore supplies a normal with exactly \(|S|-1\) distinct dot products, directly from the paper’s definition.
