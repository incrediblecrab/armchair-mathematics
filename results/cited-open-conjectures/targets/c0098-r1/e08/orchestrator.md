{
  "action": "deepen",
  "reason": "A product-set bound would exclude the two-section case for every prime, not just at p=31. If r=2, it gives E≥n₁+n₂−k=p−2k, while the two sections and the axis already contribute at least 2k+1 directions.",
  "hypothesis": {
    "idea": "Encode (x,y,0) by g(t)=x+yt and (u,0,v) by h(t)=u+vt. Their mixed direction is indexed exactly by g⁻¹h(t)=(u−x)/y+(v/y)t. For the resulting sets X,Y in AGL(1,p), prove |X⁻¹Y|≥min(p,|X|+|Y|−k), where k is the richest-line size.",
    "why": "Normalize X⁻¹ by translation to a set W containing the identity and work in G=⟨W⟩. If |X|≤k the bound is immediate; otherwise |G|≥p, since every subgroup of order less than p fixes a field element and its cosets lie on affine lines in the coefficient plane. Inversion preserves collinearity. Hamidoune’s 1-atom argument gives the minimum boundary |WT|−|T|, for nonempty T with WT≠G, as (c−1)|H| for a proper subgroup H, where c≥2 counts cosets met by W or W⁻¹. If |H|<p, each coset holds at most min(k,|H|) points, so the boundary is at least |W|−k. If |H|≥p, the boundary is already at least p.",
    "compute": "Verify the atom argument in both multiplication orientations and handle Y one right coset of G at a time; a filled output coset already contributes at least p. Cross-check the bound by exact enumeration at small primes. Then apply the resulting cut n_i+n_j−k≤p−1−d_i−d_j to every pair of sections in the p=31 budget search before computing planar capacities."
  }
}
