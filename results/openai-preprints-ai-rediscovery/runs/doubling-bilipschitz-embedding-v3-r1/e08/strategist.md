[
  {
    "idea": "Reduce P to compressing squared Euclidean distances on point clouds of fixed ambient dimension.",
    "why": "Assouad’s theorem applied to the half-snowflake gives, for each finite b-doubling Hilbert set, points u in ℝ^{m(b)} with d(x,y) ≤ ‖u−v‖² ≤ L(b)d(x,y). Conversely, any Hilbert metric comparable within L to squared distances on a cloud in ℝᵐ has doubling bounded in terms of m,L by Euclidean packing. Thus the finite-uniform reduction makes this an equivalent problem: exploit the Hilbert promise on a fixed-dimensional domain.",
    "compute": "First formalize an unconditional factorization. Set t=‖u‖², p(u)=(1+t)u and n(u)=((1−t)u,t,√2 uuᵀ), using the Frobenius norm on matrices. Expand to prove ‖p(u)−p(v)‖²−‖n(u)−n(v)‖²=‖u−v‖⁴.",
    "progress_signal": "A Lean lemma producing a bounded-rank approximation to the squared-distance matrix from any supplied half-snowflake chart. It isolates positivity, not ordinary rank, as the remaining issue: on u=0,1,2 the quartic matrix gives a pinned Gram determinant of −48."
  },
  {
    "idea": "Search for a negative certificate by routing weighted demands, without guessing a target dimension or a demand coloring.",
    "why": "Choose nonnegative pair weights with Σw_xy d(x,y)=1 and let M be the maximum of Σw_xy|g(x)−g(y)| over real 1-Lipschitz g. A chart into ℝᵏ of distortion D implies kDM≥1: normalize each coordinate to be 1-Lipschitz and use ‖·‖₁≥‖·‖₂. Thus M tending to zero at fixed doubling would disprove P by the finite-uniform reduction.",
    "compute": "On small clouds, minimize t by one LP. For each total order of the vertices, orient all demands downhill and require a nonnegative transport flow with the same divergence and cost at most t. Use shared weights but separate flows for each order. Transport duality makes the optimum exactly min_w M. Benchmark with equal normalized demands on the two diagonals of a unit square: routing across sides gives M≤1/√2, and a coordinate projection attains equality.",
    "progress_signal": "Explicit weights and flows give an upper certificate checkable using only triangle inequalities. The next meaningful result would be a recursion decreasing the certified M while preserving a verified doubling bound; a single value below one is not an obstruction."
  },
  {
    "idea": "Settle the bounded-exponent abelian orbit case by turning metric ball covers into subgroup filtrations.",
    "why": "For a finite abelian group of exponent q with a translation-invariant b-doubling metric, cover B(2r) by translates C+B(r), discarding unused centers so every c has distance <3r from zero. Since B(r)+B(r)⊆C+B(r), iteration gives ⟨B(r)⟩⊆⟨C⟩+B(r). Every element of ⟨C⟩ uses at most (q−1)b summands. Hence ⟨B(r)⟩⊆B(Kr) for K=1+3(q−1)b, regardless of the Hilbert realization.",
    "compute": "Prove the subgroup inclusion first for Boolean groups, where repeated centers cancel. Then define ρ(x,y) as the minimum over chains of their largest step. The inclusion gives ρ≤d≤Kρ. At scales differing by four, bound the number of child cosets by packing and encode siblings by distinct standard basis vectors, reusing coordinates at every level.",
    "progress_signal": "A dimension and distortion bound depending only on b,q: after the first differing child label, the geometric tail has norm at most one third of that first difference. This excludes all bounded-exponent abelian orbit families as counterexamples, not just orthogonal product grids."
  }
]
