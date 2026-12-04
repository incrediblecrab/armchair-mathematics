REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained the exact characteristic window for exponent \(a=1\). For \(a=2\), **every characteristic survives through budget 19**. The budget-19 conclusion uses a counting correction to the failed assertion in turn 9; it is not a Lean certificate.

Let \(S_a(M)\) be the characteristics of algebraically closed fields \(K\) passing \(W_K(m)\le(m+2)^a\) for every \(1\le m\le M\). The linear window is:

| \(M\) | \(S_1(M)\) |
|---|---|
| 1–3 | All characteristics |
| 4 | \(\{2,3,5,7\}\) |
| 5–6 | \(\{2,3\}\) |
| 7 | \(\{2\}\) |
| 8 and higher | Empty |

**Why characteristics drop out.** At \(m=4\), use \((x+e)^2\) with two unused witness bits. Its Boolean sum is \(8x^2+8x+4\). To test six-gate output circuits, trim gates outside the output cone, merge repeated input leaves, and replace each scalar leaf by an independent parameter. A connected cone with \(L\) leaves needs at least \(L-1\) binary gates. Thus a nonconstant six-gate output in \(x\) has at most two scalar leaves. Enumeration gave 1200, 1016 and 135 distinct formal outputs with zero, one and two scalar leaves, respectively. Matching all coefficients excluded characteristic zero. Nonzero constant equations, univariate Bézout identities, and the zero discriminants of the six remaining two-scalar templates restricted the modular check to 17 primes. Exactly \(2,3,5,7\) allowed a solution; in characteristic two the target is already zero.

At \(m=5\), use \((x+e)^4\), with no unused bit in characteristic 5 and one unused bit in characteristic 7. The respective output coefficient vectors in ascending degree are \((1,4,1,4,2)\) and \((2,1,5,1,4)\). For seven gates, the support screen left 702 one-scalar and 21 two-scalar formal outputs. None matched: the coefficient equations generated the unit ideal in both characteristics. Three scalar leaves together with \(x\) would force a read-once tree and hence an affine output.

Finally, let \(h=(x+e)(y+e)\). Use \(h^2\) at \(m=7\) in characteristic 3 and \(h^3\) at \(m=8\) in characteristic 2. For power \(k\), the target is \((xy)^k+((x+1)(y+1))^k\). The nine-gate characteristic-3 screen left 455 one-scalar and 38 two-scalar outputs after ground-equation rejection; the ten-gate characteristic-2 screen left 654 and 46. None had a proper coefficient ideal. Zero scalar leaves cannot produce the constant term. With at least three scalar leaves, each visible leaf has at most one path to the output at nine gates, or two at ten gates, insufficient for degree \(k\) in that variable. These exclusions therefore hold even with output scalars from the algebraic closure.

**Why the listed characteristics actually survive.** With no used witness bit, scaling the original output for unused bits costs at most two extra gates. With no visible input, one constant suffices. Through \(m=3\) the only mixed cones use \(x,e\) and one binary gate, giving an affine sum. At \(m=4\) every mixed cone still has only those two leaves. Enumerating their outputs, including every allowed unused-bit count, found circuits within budget over each of the four surviving prime fields.

At \(m=5\) the same two-leaf check passed in characteristics 2 and 3. A three-leaf cone is a tree: with one visible variable its sum is affine; with two, the sum is affine in \(x+y\) or \(xy\), or has form \(\alpha x+\beta y\) or \((\alpha x+\beta)y\), up to exchanging variables. Each costs at most seven gates. At \(m=6\), a three-leaf cone has at most one excess wire beyond a tree. A single visible variable therefore has degree at most two, and quadratic Horner evaluation costs at most eight gates, irrespective of verifier scalars. For the remaining \(x,e\) and \(x,y,e\) cones, exact searches found eight-gate-or-smaller circuits for all 24 and 22 targets in characteristic 2, and all 193 and 145 in characteristic 3.

At \(m=7\) in characteristic 2, the search covered 169 distinct outputs for mixed cones with at most three leaves. It treated a possible verifier scalar as a **formal variable**, so the resulting nine-gate bound specializes to arbitrary scalars, not just \(0,1\). A four-leaf cone is read-once. Boolean summation multiplies the child sums at a product; at an addition a child's contribution vanishes if the other child contains a bit, since it is repeated an even number of times. Replacing bit leaves by \(1\) and applying these rules suffices within budget.

**Quadratic window and the budget-19 repair.** Write \(v,r,c,I\) for the numbers of used visible leaves, bit leaves, scalar leaves and binary gates. Put \(L=v+r+c\) and \(\delta=I+1-L\). This last quantity counts excess outgoing wires, with repeated operands counted twice. The number of paths from a leaf to the output is at most the product of reachable fanouts, hence at most \(2^\delta\). It bounds that variable’s individual degree.

Turn 7 scanned the integer profiles \(L+I\le m\), taking the cheapest of these constructions:

- Dense Horner evaluation costs \(v+3N-2\), where \(N\) counts visible monomials of total degree at most \(m\) and individual degrees at most \(2^\delta\). The exponent set is downward closed, so recursive Horner uses \(N\) coefficients and \(N-1\) multiply/add pairs.
- Direct Boolean evaluation shares each binary gate across assignments agreeing on its bit scope. Binary gate \(j\), numbered from one, depends on at most \(j+1\) leaves, so it needs at most \(2^{\min(r,j+1)}\) copies. Add shared inputs, \(2^r-1\) output additions, and at most two gates for unused bits.
- For \(\delta=0\), sum a tree recursively, scaling each child of an addition by the assignment count of its sibling. For \(\delta=1\), there is one twice-used node \(H\). On its tree compute the first two moments: at products they multiply componentwise; at additions the second moment is \(n_B A_2+2A_1B_1+n_A B_2\), where \(n_A,n_B\) are assignment counts. Both moments together need at most 11 gates per binary node. Outside that tree, replace the two uses by \(z\) and carry coefficients through degree two, at most eight gates per binary node. Contract the three output coefficients with the moments of orders zero through two.

This covered every profile through \(m=18\). At \(m=19\) the sole miss was \((v,r,c,I)=(2,6,0,11)\), with \(\delta=4\). If a visible leaf cannot reach some fork, its degree is at most eight. There are then at most \(\sum_{i=0}^8(20-i)=144\) visible monomials, giving 432 gates.

Otherwise both visible leaves reach the first fork \(H\). Its input cone is a read-once tree whose only exit is \(H\). For \(s=0,\ldots,6\) bits inside it, the maximum numbers \(B\) of distinct polynomials \(H(x,y,e)\) over the integer Boolean assignments were \(1,2,4,8,13,21,33\). These counts came from recursively splitting the leaves into two nonempty disjoint scopes and taking all pairwise sums or products of their value sets. Reduction to a field cannot increase the counts.

Compute each distinct value once using at most \(s+1\) binary gates. The outside sum is a univariate polynomial in that value of degree at most 16 by the path bound. Either use 17 shared coefficients and 32 Horner gates per value, or enumerate the \(2^{6-s}\) outside assignments using \(10-s\) binary gates per assignment and then add.

The failed assertion charged a scalar and multiplication for every value’s multiplicity. **No multiplicity scalars are needed:** add the already-computed outside outputs with repetitions, using \(2^s-1\) additions. Including four shared inputs and two gates for unused bits, the corrected bounds for \(s=0,\ldots,6\) are \(56,92,166,318,437,394,432\). All are below \(441=(19+2)^2\). The later characteristic-two block calculation in turn 9 did not execute, so it supplies no further window.

The finite patching line thus excludes one common linear bound across all characteristics. For the quadratic bound it gives the opposite finite result: an empty window, if one exists, must extend past 19. Neither calculation provides obstructions for unbounded exponents or a field with a polynomial bound at every budget.
