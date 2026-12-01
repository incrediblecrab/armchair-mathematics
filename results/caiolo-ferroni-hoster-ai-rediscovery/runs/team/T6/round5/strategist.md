[
  {
    "id": "H1",
    "idea": "Test duals of rank-three matroids with two independently adjustable line sizes. Use a construction in which every parameter pair is realizable.",
    "why": "The evidence favors the conjecture, but the Eulerian separator has not been tested for these larger ground sets. Choosing line sizes k and q with 4 ≤ k < q tests two correction directions rather than the three-point-line correction, which vanishes at every separator.",
    "compute": "Take q=5,7,11 and k=4,5 with k<q. On A×F_q, A={0,…,k−1}, retain i of the k vertical lines and j of the q² graphs y=ux+v; declare every uncovered pair a two-point line. Distinct retained lines meet at most once, so this defines a simple rank-three matroid. For its dual, n=kq and Γ=Γ(U_{n−3,n})+iC_{n,q}+jC_{n,k}. Compute each correction from the one-line model by counting flats by their sizes inside and outside that line. Test the four corners of 0≤i≤k, 0≤j≤q² at the Eulerian Γ-roots −e₁,…,−e_g, ordered outward from zero.",
    "progress_signal": "If all four corners have positive degree-g coefficient and (−1)^(ℓ−1)Γ(−e_ℓ)>0 for every ℓ, affinity certifies the whole rectangle. If a sign fails, Sturm-test the integer pairs. A hit requires explicit retained lines (take the first i and j lexicographically), exact H*, and a negative-axis Sturm count below the square-free degree—not merely a missed separator."
  },
  {
    "id": "H2",
    "idea": "Test projective cones whose apex and base use different field sizes. In F_Q^a ⊕ F_Q^b, with Q=p^s, take all projective points whose projection to the second factor is zero or projectively F_p-rational.",
    "why": "At s=1 this is full projective geometry. As s increases, the number of lifts of a base flat grows with Q while the number of base subflats stays fixed. This changes the relative weights of flags through and away from the apex without any uncertainty about which subspaces are spanned.",
    "compute": "Classify a spanned subspace W by (j,k)=(dim(W∩F_Q^a),dim(proj W)). Inside it the count of type-(i,h) subflats is [j choose i]_Q [k choose h]_p Q^((j−i)h): the Gaussian factors choose the intersection and projection, and the last factor counts lifts. Use this table in Propositions 4.6–4.7 to compute H* and Γ for p=2,3,5, s=1,…,8, a≥1, b≥2 and 5≤a+b≤10.",
    "progress_signal": "A rank-five or rank-six ratio 4ac/b² above the logged K₇ value identifies a stronger lead; only a ratio above 1 certifies failure. In any rank, report the parameters, exact H*, and a square-free Sturm deficit for a hit. For a near miss, fix (a,b,p) and compute the discriminant and leading coefficient symbolically in Q: if neither vanishes on Q≥p and Γ at Q=p has simple negative roots, that excludes every extension degree for that triple."
  },
  {
    "id": "H3",
    "idea": "Test the rank-seven bicircular matroid of three internally disjoint paths of lengths 2,3,3 between two vertices. Orient the paths toward the same terminal; give the first edge of path one, middle edge of path two, and last edge of path three multiplicities u,v,w≥2. Double every other edge.",
    "why": "Bicircular independence permits one cycle per connected component. Two disjoint cycles are independent, but joining them creates a dependency. Thus changing a marked bundle affects flags through the other paths, unlike independent block capacities followed by a truncation.",
    "compute": "Enumerate flat candidates with each bundle absent, singleton, or full; two edges already span their bundle. Reject a candidate if adding an omitted edge preserves rank, using rank=7−(number of tree components, including isolated vertices). In a nested flag the singleton label of each bundle is chosen at most once, so every flag count, hence Γ, is multiaffine in u,v,w. Eight exact flag computations on {2,3}³ determine Γ everywhere. Scan 2≤u,v,w≤64 using its cubic discriminant.",
    "progress_signal": "A negative discriminant gives an exact certificate: report (u,v,w), the discriminant, and the expanded H*=(1+x)^6Γ(x/(1+x)^2). Conversely, a positive constant and nonnegative remaining coefficients of the discriminant in u−2,v−2,w−2 would exclude the entire infinite family, not just the scan."
  }
]
