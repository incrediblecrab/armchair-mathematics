REPORT:

**No counterexample exists in this slope family.** Of the 23 specified slopes, all 23 capped quotients satisfy the face hypothesis and have effective \(\varphi[t]\); all 46 uncapped quotients fail the face hypothesis. The exact computation extends the exclusion to every primitive slope. It does not settle Corollary 7.10 in general.

**Face certificate.** Use the lattice basis \(T=(v_5,a,b,c,R,U)\), with coordinates \((x_1,x_2,x_3,x_4,r,u)\). The quotient retains the four \(x_i\) and sets \(z=-qr+pu\). For either uncapped sign, the forms \(4(x_3+x_4)-\epsilon x_2\) and \(4(x_3+x_4)+\epsilon x_2\) expose the orbits of \(b\) and \(b+\epsilon a\), respectively. Their images are rectangles of \(z\)-widths \(|q|\) and \(|q-\epsilon p|\). At least one width is nonzero, giving a two-face. On that face \(x_3+x_4=1\) and \(h\) exchanges \(x_3,x_4\), so there is no \(h\)-fixed lattice point.

For the capped seed, **148 of 149** nonedge face orbits upstairs have whole-stabilizer witnesses. The exception is the \(hg\)-stable tetrahedron with vertices \(hb,gb,h(b+a),g(b+a)\), exposed by \(-x_3+2x_4=2\). Its projected pairs have \(z\)-coordinates \((0,q)\) at \(x_2=0\) and \((0,q-p)\) at \(x_2=1\). For odd \(p\), one pair has an integral \(hg\)-fixed midpoint. Every other required witness projects from the full preimage face, which has the same stabilizer. For even \(p\), both midpoints are nonintegral and these are the only possible integral \(x_2\)-levels. Thus the capped quotient satisfies the face hypothesis **exactly when \(p\) is odd**.

**Closest result.** At capped slope \((1,0)\), the target character \((h,g)=(+,-)\) has degree-three multiplicity **\(1\)**, not the upstairs uncapped value \(-1\). The counts are for the actual quotient dilates. Trace order is \(1,h,g,hg\); multiplicity order is \(++,+-,-+,--\).

| \(m\) | Fixed-point counts \(\chi_{mP}\) | Multiplicities in \(\varphi_m\) |
|---:|---|---|
| 0 | \((1,1,1,1)\) | \((1,0,0,0)\) |
| 1 | \((13,5,5,5)\) | \((4,1,1,1)\) |
| 2 | \((74,16,14,16)\) | \((6,2,1,2)\) |
| 3 | \((274,36,30,36)\) | \((3,1,0,1)\) |
| 4 | \((779,69,55,69)\) | \((0,0,0,0)\) |

**All-slope check.** From the capped seed’s 26 facets, I computed the real \((r,u)\)-fiber over each required integral base point and counted every integer between its projected endpoints. The endpoint formulas are linear on the unimodular slope cones bounded by
\[
(0,-1),\ (1,0),\ (2,1),\ (1,1),\ (0,1).
\]
The required fiber vertices through \(m=7\) are half-integral, so endpoint rounding requires only three primitive parity classes per cone. Across those 12 cases, the componentwise minimum multiplicities in degrees \(2,3,4\) were respectively \((6,2,1,2)\), \((3,1,0,1)\), and \((0,0,0,0)\). Adding twice either bounding ray had nonnegative multiplicity increments in every degree. Degrees \(5,6,7\) were identically zero.

There is no untested tail: at each involution the fixed polytope is half-integral of dimension three, so \((1+t)^2\varphi[t](g)\) has degree at most seven. Vanishing in degrees six and seven forces every subsequent coefficient to vanish; the identity numerator already has degree at most five. Thus larger slopes cannot recover the negative multiplicity.
