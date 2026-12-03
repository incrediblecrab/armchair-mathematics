{
  "action": "deepen",
  "reason": "The first proof gap is at a cut vertex, not in the 50 numerical profiles. A bridge comparison handles blocks separated by bridges, but not two cycles sharing a vertex. There is a concrete rooted inequality to test for that remaining case.",
  "hypothesis": {
    "idea": "Rooted broom inequality: let A be connected, let x have eccentricity h in A, and attach l new leaves at x. Replacing A by a length-h path rooted at an endpoint, while retaining the l leaves, does not increase R.",
    "why": "Suppose A and B meet only at x, and B has height at least h from x. Replacing A by the path preserves radius: eccentricities in B are unchanged, and no vertex on the A side beats x. Write k=deg_A(x), l=deg_B(x), and b=sum_{u in N_B(x)} 1/sqrt(d_u). In R(original) minus R(replacement), the only term depending on B beyond l is b(1/sqrt(k+l)-1/sqrt(1+l)). Its coefficient is nonpositive, so l leaves, giving b=l, are the worst case. Thus the broom inequality would justify pruning the shorter side even when two cyclic blocks share x; the retained cyclic side rules out the even-path exception.",
    "compute": "First check the bridge analogue exactly: compare the detached cap plus one outside leaf with a path of the same rooted height using the Yang–Lu diameter bound. Restoring the outside endpoint's true degree only improves the comparison, since the cap's first vertex has degree at least two. Then test the broom inequality for k>=2 on rooted end blocks and decorated lobes, varying l symbolically via the exact R difference. Seek a proof uniform in l or an explicit obstruction. If the leaf bound fails, reinstate the actual b and compute the glued graph's exact R and radius before treating it as evidence against the statement."
  }
}
