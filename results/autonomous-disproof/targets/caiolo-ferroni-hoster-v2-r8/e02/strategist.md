[
  {
    "idea": "Test whether merging hyperplanes of two different sizes can make the rank-6 paving discriminant negative. Use the 759 octads of the Witt design S(5,8,24), equivalently the weight-8 supports of the extended binary Golay code. In lexicographic order, keep the first a octads intact and shorten each of the next b to its seven smallest points, with a+b≤759. These blocks and all 5-sets contained in no block are the hyperplanes.",
    "why": "Distinct octads intersect in at most four points, so every parameter pair defines a matroid. Only rank-5 flags change: an intact octad merges 56 uniform coatoms, whereas a shortened one merges 21. Their effects on flags through lower ranks need not be proportional.",
    "compute": "Start from U(6,24). For a flag using rank 5, let t be its largest lower rank, or 0 if absent. A block of size h changes its count by [binom(h,t)−binom(h,5)binom(5,t)] times the number of prescribed lower flags inside a fixed t-set. Flags omitting rank 5 are unchanged. Apply Theorem 4.9 once to each correction, giving Γ=Γ_uniform+aΔ₈+bΔ₇.",
    "progress_signal": "Minimize D=γ₁²−4γ₀γ₂ over all 289180 integer pairs. A negative minimum gives an explicit parameter to verify by QH*=C. A nonnegative minimum excludes every mixture, even with noncanonical choices of octads."
  },
  {
    "idea": "Test characteristic-dependent simplicial matroids containing a triangulated real projective plane. On vertices {∞}∪Z/5, take the ten triangles P={ {∞,i,i+1}, {i,i+1,i+3} : i∈Z/5 }. Adjoin any three, four, or five of the ten missing triangles. Use their oriented edge-boundary columns over F₂ and F₃.",
    "why": "The same ten columns of P have rank 9 over F₂ but are independent over F₃. The added triangles also create lower-rank dependencies. Comparing fields on identical supports tests how that characteristic-dependent relation changes flags, rather than merely changing the number of points.",
    "compute": "Take one addition set per orbit under vertex permutations preserving P. Each matrix has at most 15 columns, so enumerate its subset ranks and flats exactly. On flat covers use the minimum-new-element label of §6.1. Count chains by last label and whether the previous comparison was an ascent; forbid consecutive ascents and a final ascent. Weight each ascent by z to obtain Γ directly from Theorem 4.9.",
    "progress_signal": "First recover ranks 9 and 10 on P as a field-sensitive control. For each extension, compare the negative Sturm root count of Γ/gcd(Γ,Γ′) with its degree. A deficit, verified by QH*=C, gives a certificate consisting of the triangle list, field, polynomial, and Sturm variations."
  },
  {
    "idea": "Test both fibers of binary quadratic forms in dimensions 6, 8, 10, and 12. On F₂^(2m) let q₊=Σᵢv₂ᵢ₋₁v₂ᵢ and q₋=q₊+v₁²+v₂². For each form and ε∈{0,1}, take as columns all nonzero v with q(v)=ε.",
    "why": "A totally singular subspace contributes every nonzero point to the zero fiber and none to the one fiber. Nondegenerate subspaces contribute to both. Thus flag counts distinguish subspaces of the same dimension throughout the lattice, unlike full projective geometry or a restriction selected by a pencil.",
    "compute": "For one representative W of each restricted-form isometry type, tabulate its hyperplanes by type. Multiply successive incidence tables and divide by ∏ⱼ₌₁ᵈ(2ʲ−1) to count codimension-d subspaces without counting their flags multiple times. Only then retain subspaces spanned by their selected fiber points: these are exactly the flat spans. Using the resulting lower-flat counts, compute the bottom row of F=Q⁻¹ from FQ=I and then H*=FC.",
    "progress_signal": "For each of the 16 parameter choices, record the integer H* and Sturm variations of its square-free part at −∞ and 0. A count below the square-free degree certifies failure; equality excludes that parameter without mistaking a repeated root at −1 for a nonreal pair."
  }
]
