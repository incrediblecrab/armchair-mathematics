[
  {
    "idea": "An equal-radius center edge at orders 21–28 could join two limbs with unusually small Perron coordinates at their attachment sites. Include identical non-brooms, inequivalent roots of the same tree, and nonisomorphic limbs.",
    "why": "Exact equality of the limb radii removes one source of eigenvalue separation. The limbs need only share their Perron root, not their entire spectrum, so searching only for cospectral trees would miss candidates.",
    "compute": "Enumerate unrooted limbs H of orders 9–14. Cache P_H=det(xI−A_H) and D_a=P_(H−a) for each root orbit. Bucket limbs by the irreducible factor containing their largest root r. Within a bucket, set w_a=D_a(r)/P′_H(r). Reject a join if w_a w_b ≥ U_n², where U_n²=1/max_k (k−1)^(n−2k−2) over admissible k≥3: its λ₂ is below r, while Perron-vector compression gives λ₁≥r+√(w_a w_b). For survivors, isolate the two largest roots of P_H P_J−D_a D_b by Sturm counts.",
    "progress_signal": "Record the closest non-comet join by its two rooted limbs. A win requires a rational upper bound on its gap strictly below the minimum of the certified lower bounds for every same-order comet, including the path."
  },
  {
    "idea": "At odd orders 21–29, test a degree-two center with two equal-order resonant branches. Testing doubled rooted branches suffices even for nonisomorphic resonant pairs.",
    "why": "For branches with common radius r, interlacing gives λ₂=r. Write m_i(x)=P_(H_i−a_i)(x)/P_H_i(x). Above r, the mixed pair’s Perron root solves x−m₁(x)−m₂(x)=0. Its left side is the average of the two strictly increasing functions x−2m_i(x), so at least one doubled branch has no larger gap at exactly the same order.",
    "compute": "For every rooted tree (H,a) of order h=10,…,14, join two copies through one new vertex. Isolate r, the largest root of P_H, and R, the largest root of xP_H−2P_(H−a). A cheap rejection is to find a rational t>r+U_(2h+1) with tP_H(t)−2P_(H−a)(t)<0: then R>t. Compare the remaining differences R−r to certified comet gaps.",
    "progress_signal": "A strict win gives the explicit witness (H,a) doubled through the center. If every diagonal gap is at least G_(2h+1), the averaging argument excludes the entire same-order, degree-two resonant class at those five orders, not just the identical pairs."
  },
  {
    "idea": "On a long asymmetric bridge, different-sized heads could be nearly resonant after attachment even when their bare Perron radii differ. Search by the energy of each head attached to a semi-infinite path.",
    "why": "Using a smaller head on one end leaves more vertices for the bridge than repeating the larger head. That trade is worth testing when the two path-attached energies are nearly equal, so the extra bridge length weakens coupling without introducing comparable detuning.",
    "compute": "Enumerate rooted heads of orders 5–10 with root degree at least two. Isolate each energy z>max(2,ρ(H)) satisfying P_H(z)²−zP_H(z)D_a(z)+D_a(z)²=0 and 0<P_H(z)/D_a(z)<1; the inequality selects the decaying path solution. In each unit bin of z², take up to 16 unequal-order pairs with the smallest strictly positive energy differences. For n=27,31,35,39 join their roots by a path of n+1−|H|−|J| edges. Compute the finite tree’s characteristic polynomial by the tree matching recurrence and isolate its two largest roots.",
    "progress_signal": "Rank the finite joins by certified gap ratio to G_n, not by the infinite-path energy difference. A ratio interval wholly below one certifies a counterexample; intervals wholly above one add evidence for the conjecture only within this shortlist."
  }
]
