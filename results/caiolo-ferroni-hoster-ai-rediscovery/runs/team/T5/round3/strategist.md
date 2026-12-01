[
  {
    "id": "H1",
    "idea": "Test the log’s untried mixed-scale gluing: the parallel connection P of each marked Vámos matroid V₂ or V₃ with AG(4,q) at its origin p, and the 2-sum P−p.",
    "why": "The affine roots approach −1 as q grows. The two Vámos marks have different circuit incidences, so deleting p changes different flag counts precisely where the affine roots are clustering. The earlier fixed interlacer does not settle these four families.",
    "compute": "Represent a P-flat by flats (F,K) of the two factors agreeing on membership of p; its rank is rk(F)+rk(K)−1_{p∈F}. For P−p keep all pairs omitting p, and keep a pair containing p exactly when F−p or K−p still spans p on its side. In an affine a-flat there are q^(a−h)[a:h]_q affine h-flats, of which [a:h]_q contain p if the parent contains p; count the empty flat separately. Apply Propositions 4.6–4.7 on these types to get the four rank-8 gamma polynomials G(q,t). Treat q=2 separately: deleting p from a binary affine line leaves only one point. For q≥3 compute the cubic discriminants symbolically and isolate their sign intervals.",
    "progress_signal": "A negative discriminant at a specific prime power q, together with the exact H*(x)=(1+x)^7 G(q,x/(1+x)^2), certifies a counterexample. A sign chart excluding this for all prime powers, with any degree drops checked separately, would instead strengthen the current evidence favoring the conjecture."
  },
  {
    "id": "H2",
    "idea": "Target the rank-6 quadratic obstruction in Figure 5 using a nonpaving transversal matroid. Take the six edges of K₄ as matching slots; for each vertex i give n_i≥4 elements access to its three incident slots. Independence means matchability to distinct slots.",
    "why": "One vertex class has rank 3 and two classes together have rank 5. A flag can therefore encounter a saturated class and then a saturated pair, unlike in the paving search. Figure 5 gives a precise target: its gamma polynomial is 4+19t+23t², with discriminant −7.",
    "compute": "For class counts c_i and slot sets A_i, use rk(c)=min_I(|⋃_{i∈I}A_i|+Σ_{i∉I}c_i). A flat has each c_i in {0,1,2,n_i}: three elements span their class. Filter these 256 types by testing single-element additions. A fixed flat of type c contains ∏_i binom(c_i,b_i) flats of each flat type b≤c. Compute G=g₀+g₁t+g₂t² by the lower-flat recursion. Each flag distinguishes at most two elements per class before taking the whole class, so each g_j has degree at most two in each n_i. Recover all three exactly from the 81 tuples in {4,5,6}⁴.",
    "progress_signal": "Search the resulting D=g₁²−4g₀g₂ for a negative value at integer n_i≥4. Report the tuple, D, and H*=g₀(1+x)^5+g₁x(1+x)^3+g₂x²(1+x). Conversely, nonnegative coefficients of D after n_i=4+y_i would exclude the entire four-parameter family."
  },
  {
    "id": "H3",
    "idea": "Test partially marked Dowling arrangements in ranks 9–14. Use the complex vector matroid on e_i for i≤k and e_i−ζ^a e_j for all i<j and 0≤a<m, where ζ is a primitive m-th root of unity.",
    "why": "Forcing a coordinate to zero gives a contraction in which every remaining coordinate is marked; identifying coordinates up to phase can leave many unmarked. Changing m weights these two kinds of flags differently. In these ranks the gamma polynomial can lose two conjugate pairs without its discriminant becoming negative.",
    "compute": "Start with m=2,…,16,32,64,256. Group intersections by their identically zero coordinates Z and a partition of the remaining coordinates into b blocks, with m^(n−|Z|−b) phase choices per partition. A singleton Z is allowed only at a marked coordinate. The upper interval has b coordinates: mark all if Z is nonempty, otherwise mark blocks of size ≥2 or containing a marked index. Use these counts in Propositions 4.6–4.7. At fixed n,m only the endpoints k=0,n need independent computation: a flag encountering a singleton zero set can encounter only one such index, so G_k=G₀+(k/n)(G_n−G₀).",
    "progress_signal": "For every integer k, Sturm-count the negative roots of S=G_k/gcd(G_k,G_k′). A count below deg S certifies nonreal roots because G_k has nonnegative coefficients and positive constant term; report n,m,k, the exact H* and the Sturm variations. In the other direction, rational separators shared by the endpoint polynomials would exclude every k at that n,m."
  }
]
