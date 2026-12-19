[
  {
    "idea": "Test centrally symmetric sets at p=11 and 13. They come within two directions of a counterexample, but the §7 obstruction below shows that this gap is sharp.",
    "why": "For p≡1 mod 3, let H be the subgroup of order (p−1)/3 in F_p×. The set {0} ∪ H e₁ ∪ H e₂ ∪ H e₃ has p points and contains the standard affine frame. Its directions are exactly the three axes and [eᵢ−h eⱼ] for i<j and h∈H: exactly p+2. The search tests whether rearranging antipodal pairs can save two directions.",
    "compute": "Translate the center to 0 and send three independent antipodal representatives to e₁,e₂,e₃. Enumerate the remaining two antipodal pairs at p=11 or three at p=13, pruning once the direction count exceeds p. Normalize each difference by its first nonzero coordinate before counting.",
    "progress_signal": "At p=13 the subgroup example must give 15 directions. For any proposed hit in any search, output all p distinct points, a nonzero affine-frame determinant modulo p, and the sorted list of at most p normalized directions recomputed from all unordered pairs."
  },
  {
    "idea": "Test caps: sets with no three collinear whose parallel chords form near-perfect matchings.",
    "why": "One direction covers at most (p−1)/2 pairs of a cap. Covering all p(p−1)/2 pairs with at most p directions therefore requires exactly p matchings, each missing one vertex. Each vertex is missed once. Adding a dummy vertex paired with the missed vertex turns these matchings into a factorization of the edges of K_(p+1) into perfect matchings.",
    "compute": "At p=7 enumerate all such factorizations on F₇ ∪ {∞} by exact cover from the 105 perfect matchings of K₈. The field labels can serve as first coordinates: at most p direction-orthogonal planes cannot cover the dual vector space, so some linear functional separates all points. Delete ∞. For each factorization solve over F₇ for heights h(t), requiring (h(t)−h(s))/(t−s) to be constant within each matching.",
    "progress_signal": "The kernel contains 1 and t. Dimension at least four supplies f,g with 1,t,f,g independent; then (t,f(t),g(t)) has affine rank three and at most seven directions. Maximum nullity at most three rules out every cap at p=7, not just caps with cyclic symmetry."
  },
  {
    "idea": "Test nonplanar height lifts of the low-direction planar graph (t,tχ(t)), where χ is the quadratic character and χ(0)=0.",
    "why": "The planar graph has m=(p+3)/2 slopes: +1, −1, and (1+u)/(1−u) for nonsquares u. A lift using at most p directions must leave at least 2m−p=3 planar slopes unsplit, meaning that all chords of each such slope have the same height difference divided by their first-coordinate difference.",
    "compute": "For p=11,13 enumerate triples of unsplit slopes. Subtract an affine height function to pin three noncollinear base points to height zero. Impose the unsplit conditions by modular row reduction, enumerate nonzero kernel vectors up to scaling, and count the full three-dimensional directions. A nonzero pinned height certifies nonplanarity.",
    "progress_signal": "No hit is possible in any of the three searches if the paper's lemmas hold. Indeed, translate a putative counterexample A to contain 0. Take its first nonzero moment F=M_{A,r}, with r≤p−2 by Lemma 7.2, and put G=∏(v·X) over its d distinct directions. Wherever G(u)≠0, the values a·u run through F_p, so F(u)=0. Thus FG vanishes on PG(2,p). By (7.17), FG=det(X^[p],X,U) with U homogeneous of degree r+d−p−1; negative degree is already impossible. Restricting to each plane v·X=0 gives v·X dividing v·U exactly as in (7.20). If d≤p+1, then deg U≤r, so Lemma 7.3 forces U=qX, contradicting FG≠0. This proves d≥p+2 without any tiling assumption."
  }
]
