REPORT:
Every complete rational simplicial \(C_{12}\)-fan of dimension seven has a cubic invariant, and hence a quartic invariant by equivariant Poincaré duality. Combined with the lower-dimensional link results in the research log, the reciprocal reduction **excludes \(C_{12}\) counterexamples to Question 4.36 of ordinary \(h^*\)-degree at most seven**. It does not settle the question for larger degrees or other groups.

**Seven-fan computation.** I screened all 80 rank-seven rational cyclotomic types, including nonfaithful actions. Write \(d\) for the image order and \(c_q\) for the cubic trace at order \(q\). For the 24 types with \(W^G=0\), the exact integer lower bounds gave:

| Image order \(d\) | Types | Smallest lower bound for \(\sum_{q\mid d}\varphi(q)c_q\) |
|---:|---:|---:|
| 2 | 1 | 36 |
| 4 | 3 | 15 |
| 6 | 9 | 9 |
| 12 | 11 | 1 |

The tight row was \(W=\Phi_2\oplus\Phi_3\oplus\Phi_{12}\). In order \(1,2,3,4,6,12\), its componentwise bounds were \((1,0,3,0,-1,-1)\). Even allowing both negative traces simultaneously, the sum is at least \(1+2(3)-2-4=1\). The actual sum is a multiple of 12, so there is at least one invariant.

The bounds use fixed Stanley–Reisner monomials, not an assumption that all traces are nonnegative. For an element \(h\) with zero fixed space, only the constant monomial is fixed before quotienting, so its trace polynomial is \(\det(1-th\mid W)\). On a one-dimensional fixed slice, the generator exchanges the two half-lines. If their carriers have cycle length \(\ell\), the trace polynomial is exactly
\[
\det(1-th\mid W)\frac{1+t^\ell}{1-t^\ell}.
\]
In the tight row the order-six possibilities \(\ell=1,3\) give cubic traces \(1,-1\), respectively. The only higher-dimensional mixed-order slice had type \(\Phi_1^3\Phi_6^2\) at order six. Its carriers are pointwise fixed, so its trace polynomial is \((1+(R-3)t+(R-3)t^2+t^3)\Phi_6(t)^2\). The cubic is \(R-4\ge2\), since the antipodal complete three-fan has at least six rays. For the other higher-dimensional slices needed in the bounds, partitioning into half-open maximal slice cones leaves only prime-power moving cyclotomic factors, which have nonnegative coefficients.

For the 56 types with \(W^G\ne0\), a fixed-slice ray has a single-cycle carrier. A carrier of length one through four suffices: restriction to its closed star lifts a cubic invariant from its complete link of dimension six through three. The only type permitting no such small carrier was the nonfaithful \(\Phi_1\Phi_2^2\Phi_3\Phi_6\). In that case both half-lines must have length-six carriers, giving generator trace polynomial \((1+t)(1+t^6)\). Its cubic trace is zero; the identity cubic is positive and all other nonidentity orders in the image are prime powers.

**Reciprocal reduction and lift.** In an interior carrier \(\tau\), round each positive ray coordinate up to write an interior lattice point uniquely as \(\sum_{v\in\tau}n_v\tilde v-b\), with \(n_v\ge1\). For a generator-stable \(\tau\) and fixed \(b\) of height \(h\), fixed repetitions give one denominator \(1-t^\ell\) per ray cycle. These cancel the determinant on \(\operatorname{span}\tilde\tau\) in Proposition 2.18. Thus the contribution to \(H_m(g)\) is exactly
\[
[t^{\,e-(m-h)}]\det(1-tg\mid V/\operatorname{span}\tilde\tau),
\qquad e=N-|\tau|.
\]
The base point \(\sum_{v\in\tau}\tilde v-b\) is interior, so \(r\le|\tau|-h\), equivalently \(e+h\le s\). A nonzero term therefore requires \(0\le m-h\le e\le s\). If \(\sigma\) supports \(b\), restriction from \(\operatorname{Star}(\sigma)\) onto \(\operatorname{Star}(\tau)\) surjects after quotienting by the linear parameters. Averaging lifts a degree-\((m-h)\) invariant of the complete link of \(\tau\) into the degree-\(m\) box summand of (15). This includes \(b=0\): then \(\sigma\) is the zero cone and its closed star is the whole fan.

Consequently, for \(s\le7\), a nonzero generator trace supplies an invariant by the lift. If the generator trace is zero, the order-six subgroup already has positive character sum in every supported degree by the \(C_6\) result in the log; the only other elements outside it have order four and contribute nonnegatively.

As a check that the negative cases are genuine, an explicit 21-ray, 504-facet prism–hexagon product fan gave cubic and quartic traces \((165,65,3,5,-1,-1)\), hence multiplicity **20** in each grade. A proper closed-star restriction using this fan had invariant source, image and kernel dimensions \((31,20,11)\) for both the zero box and a height-one midpoint box. No candidate counterexample emerged.
