[
  {
    "idea": "Search between two adjacent comet parameters at the same order. In C(k,ℓ), move j of the k leaves at each hub to the next path vertex inward, for 1 ≤ j < k and ℓ ≥ 4.",
    "why": "At j=0 the tree is C(k,ℓ); at j=k it is C(k+1,ℓ−2). Where these two comets have nearly equal gaps, an intermediate placement could beat both without adding vertices or breaking reflection symmetry.",
    "compute": "Start with 21 ≤ n ≤ 45, 3 ≤ k ≤ 9, and ℓ=n−2k. After eliminating the end branches, each new hub has response j/x + x/(x²−k+j). Use the path determinant recurrence, retaining the eliminated determinant factors, to obtain the integer characteristic polynomial. Use Sturm isolation for its two largest roots and cache the same calculation for every admissible comet at each n.",
    "progress_signal": "Prioritize orders where the two endpoint comets are the closest contenders. A certificate is (n,k,j) and rational root intervals giving a candidate gap upper bound strictly below every same-order comet gap lower bound. Beating just the two endpoint comets is not sufficient."
  },
  {
    "idea": "Search for an asymmetric spectral-center edge joining two rooted trees with close but unequal spectral radii.",
    "why": "Different end shapes can trade a vertex of branching for a vertex of handle. This can only work if both the radius mismatch and the coupling across the joining edge are smaller than the best comet gap, giving two inexpensive exact filters.",
    "compute": "Enumerate unrooted trees H,J of orders 8–13 with 21 ≤ n=|H|+|J| ≤ 26. Write p_H=det(xI−A_H). Sort by isolated Perron root and retain only 0 < |r_H−r_J| < U_n, where U_n=2^(12−n) is the paper's upper bound from C(5,n−10). For attachment vertices a,b retain only α_H(a)α_J(b)<U_n, using α_H(a)²=p_(H−a)(r_H)/p'_H(r_H). Both filters are necessary if the join is the spectral-center edge. The joined polynomial is p_H p_J−p_(H−a) p_(J−b).",
    "progress_signal": "For each surviving join, isolate the top two roots of the joined polynomial directly. A strict win against all comet gap intervals certifies the rooted pair and joining edge; an empty filtered list rules out this bounded unequal-radius mechanism."
  },
  {
    "idea": "Search for an exact resonance at a center vertex: attach two branches of different orders but identical Perron radius r to a new vertex.",
    "why": "Deleting the center leaves two copies of the eigenvalue r at the top of the forest spectrum, so interlacing pins λ₂ exactly at r regardless of the attachment vertices. Unequal orders allow this resonance without paying for two copies of the larger branch. For example, K₁,₇ and K₁,₆ with every edge subdivided once share radius √7 and give order 22.",
    "compute": "Bucket trees of orders 6–14 by their exact largest root, using its irreducible factor and isolating interval. Pair unequal orders with n=1+|H|+|J| ≥ 21. For x>r the Perron root is the unique zero of F(x)=x−p_(H−a)(x)/p_H(x)−p_(J−b)(x)/p_J(x). At each trial x, maximize F by minimizing the two branch fractions independently; this avoids enumerating all attachment pairs.",
    "progress_signal": "Choose a rational d certified below every same-order comet gap. If F(r+d)>0 by exact algebraic sign evaluation, then λ₁<r+d and λ₂=r. The branches, minimizing attachments, d, and sign certificate suffice: no subtraction of nearly equal eigenvalue estimates is needed."
  }
]
