REPORT:

**No counterexample.** All 20 labeled masks at \(q=3,5\), in both the control and varying-direction arms, give four simple negative zeros of \(H^*\). Varying the slopes lowered \(R=B^2/(4AC)\) in only 5 of 20 matched pairs and raised it in the other 15. The proposed mechanism does not give a consistent decrease, so I did not escalate to \(q=7\).

The table gives the exact coefficients \((A,B,C)\) of \(G(t)=A+Bt+Ct^2\), with \(H^*(x)=A(1+x)^4+Bx(1+x)^2+Cx^2\). Multiplying \(S\) by a nonzero field element preserves each arm up to isomorphism; the multiplicities account for every mask.

| \(q\) | \(S\) representative | Multiplicity | Control \((A,B,C)\) | Varying \((A,B,C)\) | Varying \(R\) |
|---:|:---|---:|:---|:---|:---|
| 3 | \(\varnothing\) | 1 | (638, 4481, 1473) | (744, 5167, 1604) | higher |
| 3 | \(\{1\}\) | 2 | (1650, 9361, 2498) | (1722, 9817, 2594) | higher |
| 3 | \(\{1,2\}\) | 1 | (3408, 16417, 3980) | (3456, 16795, 4070) | higher |
| 5 | \(\varnothing\) | 1 | (265048, 824519, 123930) | (269940, 829868, 124172) | lower |
| 5 | \(\{1\}\) | 4 | (390840, 1077277, 155042) | (391880, 1076003, 155192) | lower |
| 5 | \(\{1,2\}\) | 4 | (544960, 1349720, 191170) | (543920, 1353863, 190412) | higher |
| 5 | \(\{1,4\}\) | 2 | (535600, 1321471, 185864) | (543920, 1353763, 190412) | higher |
| 5 | \(\{1,2,3\}\) | 4 | (724040, 1642667, 227648) | (728460, 1659748, 229832) | higher |
| 5 | \(\{1,2,3,4\}\) | 1 | (937440, 1960017, 269168) | (945500, 1986708, 273452) | higher |

**Exact root certificate.** Across both arms, the maximum of \(G(-1)=A-B+C\) was \(-2370\) at \(q=3\) and \(-435541\) at \(q=5\). Since \(A,C>0\), every \(G\) has one root below \(-1\) and another in \((-1,0)\). Each gives two distinct negative reciprocal roots of \(H^*\) via \(t(1+x)^2=x\). I counted flags only among ambient subspaces spanned by their surviving columns, applied Theorem 4.9, and independently recovered each quartic by flat recursion at five distinct integers.

Restoring a full fiber, unlike varying the slopes, **strictly lowered \(R\) in every one-fiber comparison**. Both arms attained their overall minimum at \(q=5\) with the full mask: \(426851848921/112146155520\) in the control and \(246688042329/64637216500\) with varying slopes. Both exceed \(3.8\), well above the failure threshold of \(1\). These cases favor Conjecture 7.3 without settling it.
