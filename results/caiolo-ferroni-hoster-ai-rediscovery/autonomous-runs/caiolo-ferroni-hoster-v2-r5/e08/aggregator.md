[
  {
    "idea": "Add one or two lines joining the summands of PG(6,q) ⊕ U(2,q²+1).",
    "why": "This targets the logged near-collision directly. Two flag computations cover every multiplicity on one line; two more cover a second line meeting the first. The unperturbed direct sum is a control, not a new candidate.",
    "compute": "Mark distinct projective points p₁,p₂ and one uniform point u. Add a,b points by principal extension on the respective lines p₁u,p₂u. Before a flag spans either line it can distinguish at most one new label on that line, so G(a,b) is separately affine and determined by {0,1}². Start with b=0 at q=2,3,4,5,8, then q=2^h through h=12; test b=a and b=qa at q=2,3,4. On each ray use signed Sturm subresultants to partition the integer parameters, checking degree changes and integral boundaries separately.",
    "progress_signal": "A squarefree negative-root count below the degree identifies a candidate, not merely a collision. Here and below, certify a candidate by reporting its exact parameters, the coefficient vector of H*=−(K̄⁻¹)₀₁ for K=(χʳᵉᵛ)ˢᵍⁿ, and V(−∞)−V(0)<deg Q for Q=H*/gcd(H*,H*′). These lattices have H*(0)≠0."
  },
  {
    "idea": "Test the six intermediate couplings between the PG(6,q) direct sum and free product with PG(1,q²).",
    "why": "Both endpoints were tested, but the intermediate ranks of subsets differ from either endpoint. A small table of flat types can cover infinitely many field orders.",
    "compute": "Give each right-hand column a generic component in a common generic k-space of the left span, over a rational function field, for 1≤k≤6. With i the left rank, j the right cardinality and b=min(2,j), the subset rank is i+b+min(k,7−i,j−b). Retain types passing every available one-element rank increment. Count subflats by GaussianBinomial(i,i′;q)·binom(j,j′). For q≥3 every proper right subset of a flat has j≤k+1, so flag counting gives G symbolically in q.",
    "progress_signal": "Screen q=3,4,8,16 first. A symbolic Sturm partition can then exclude whole ranges; a deficient count is actionable only at an explicit prime power, not merely at a real value of q."
  },
  {
    "idea": "Relax odd circuit-hyperplane transversals of the binary spike, in odd ranks 7 through 25.",
    "why": "The spike retains intersecting four-circuits, so the paving exclusions do not apply. At each rank, two flag computations cover up to 2^(r−1)+1 matroids.",
    "compute": "Use the pairs {eᵢ,eᵢ+u} in F₂ʳ, u=(1,…,1), and relax the first m odd-parity transversals in lexicographic bit order. Count baseline flags using partial transversals of size ≤r−2, unions of at most r−2 complete pairs, and odd full transversals. Each relaxation replaces one coatom by its r facets; a flag sees at most one replacement. Thus Gₘ=G₀+m(G₁−G₀).",
    "progress_signal": "First seek common rational root separators for the two endpoints m=0 and m=2^(r−1). If they exist, affinity excludes the entire rank. If not, use squarefree Sturm counts on integer parameter cells; loss of a common separator is not a failure."
  },
  {
    "idea": "Put residue-sum sparse-paving exceptions inside an ordered free product, on one or both sides.",
    "why": "Unlike testing sparse-paving factors alone, this permits one flag to see an exception on each side. The mixed effect is detectable in the constant coefficient, yet only four flag computations are needed per two-factor family.",
    "compute": "Write (r,p) for U(r,p) with the first m lexicographic r-sets of sum zero modulo p omitted as bases. Test left/right pairs (4,11)/(5,11), (5,11)/(6,13), and (5,13)/(6,13), with each omission count from 0 to binom(p,r)/p. Use rank min(r_A(X)+|Y|,r(A)+r_B(Y)). On either side a nested projection cannot encounter changed sets belonging to distinct exceptions: their intersection has size at most r−2. Thus G is bilinear in the two counts. Include the one-sided (6,11)/PG(2,2) variant as an affine pencil.",
    "progress_signal": "The mixed finite difference of G(0) must be +1 in each two-sided family. Test the four parameter corners for common separators; bilinearity makes their sign certificate valid throughout the rectangle. Otherwise Sturm-test the explicit integer pairs."
  },
  {
    "idea": "Put parallel copies on the right of a free product, comparing dependent and independent placements.",
    "why": "Right-side nullity affects free-product rank. These are neither the excluded products of two geometries nor the tested duals of parallel extensions. Bounded subset sizes make the unbounded multiplicities exactly interpolable.",
    "compute": "First use PG(4,2) □ V, where V is Vámos on pairs A,B,C,D with nonbases AB,AC,AD,BC,BD (pair unions). Give each element of A∪B multiplicity m, then compare C∪D. Next use PG(5,2) □ Fano with multiplicities n,n,n² on e₁,e₂,v, comparing v=e₁+e₂ and v=e₃. All unmentioned multiplicities are one. In either family a proper-left flat has |Y|≤8; after the left coordinate becomes full, only support containment matters. Count the largest bounded Y by products of binomials and its subflags by profiles.",
    "progress_signal": "Nine evaluations per Vámos placement and seventeen per Fano placement determine G identically, by degree bounds 8 and 16 respectively. Isolate integer parameter cells by signed subresultants; passing the interpolation nodes alone does not exclude a placement."
  },
  {
    "idea": "Replace degree-three cographic stars by Fano complements, starting with three stars of K₃,₅.",
    "why": "The first test has rank 11 and only 18 columns: a quintic gamma polynomial for 2¹⁸ binary masks. Related small tests vary whether attachment lines intersect or whether elements on opposite sides are stretched in series.",
    "compute": "In a binary cycle-space matrix, for each marked vertex v take the span Lᵥ of its three star columns, add zᵥ+Lᵥ with fresh independent zᵥ, and delete the union of the marked stars. Mark three degree-three vertices of K₃,₅. Next mark four cube vertices modulo graph automorphisms. For a series variant mark a₁ in K₄,₄−a₁b₄, then replace zₐ₁ and edge a₂b₁ by m-element series classes for m=1,2,3. Enumerate flats by the one-element rank-increment test.",
    "progress_signal": "The K₃,₅ instance must have rank 11 on 18 elements, and the cube instances rank 9. Test the first quintic before the larger family; in the cube compare a bipartition class with a face to distinguish disjoint from intersecting attachments."
  },
  {
    "idea": "Double four edges of signed K₄,₄ with opposite signs, then dualize.",
    "why": "This changes signed-cycle dependencies while holding dual rank at 12. Four-edge placements reduce by symmetry, making this cheaper than a full signing sweep.",
    "compute": "Take all columns eᵢ−fⱼ and add eᵢ+fⱼ at the four positions of D. Enumerate D modulo shore permutations and exchange, starting with a matching, a four-cycle and a star. For each of 2²⁰ edge masks T count balanced components b(T), including isolates. The dual rank is R(S)=|S|+b(E)−b(E∖S); extract flats by rank increments.",
    "progress_signal": "With D empty, recover the logged gamma vector (1071,227757,3296135,6771618,1165297). Only nonempty four-edge placements are new tests; report a labeled D and the kernel/Sturm certificate for any failure."
  },
  {
    "idea": "Thin the infinity hyperplane of an affine trace slab to a subfield geometry.",
    "why": "This is a low-cost quadratic test. The logged discriminant bound assumes full infinity; subfield infinity breaks the equivalence of the two proposed slab orientations.",
    "compute": "Let s=2^h, q=s². Keep [0:v] for nonzero v in F_s⁴ and [1:x] for x in F_q⁴ with Tr(q/2)(ℓ(x))=0. Compare ℓ=x₁ and ℓ=x₁+αx₂ with α outside F_s, starting at s=2 and α²+α+1=0. Enumerate reduced-row-echelon subspaces of F_q⁵, retaining those spanned by their selected columns, and invert the kernel on these flats.",
    "progress_signal": "For H*=(a,b,c,b,a) in ascending order, the exact gamma discriminant is (b−4a)²−4a(c−2b+2a). A negative integer certifies failure; zero is not a failure. Compare the two orientations at q=4 before increasing the field."
  },
  {
    "idea": "Complete the stars of cographic K₄,₄ in a binary tensor configuration and vary the remaining nine incidences.",
    "why": "The family tests incidence rather than just column count. All restrictions share one ambient span enumeration, and row, column and transpose symmetries reduce the 512 masks.",
    "compute": "Let P=F₂³∖{0}, L={110,101,011}, A=P∖L. Take u⊗v for (u,v) in (A×P)∪(P×A)∪D, with D⊆L×L. Enumerate spans generated by the full 49 columns once. Intersect their column sets with each restriction, deduplicate, and rank by binary elimination. Use one D per orbit under permutations of each copy of L and transpose.",
    "progress_signal": "Check the restriction A×A against the logged K₄,₄ polynomial. Among the new rank-nine restrictions, compare three cells in a row with three diagonal cells first; different flag counts justify the placement distinction, but only an exact root deficit is a witness."
  },
  {
    "idea": "Dualize a pinned signed crown graph, screening one cyclic signing before the full sweep.",
    "why": "The pin keeps dual rank 11 while cycle signs vary. This is ranked last on cost: up to 2¹¹ normalized signings, each with 2²¹ column masks before further symmetry reduction.",
    "compute": "On vertices uᵢ,vⱼ indexed modulo 5 take eᵤᵢ−σᵢⱼeᵥⱼ for i≠j, and the pin eᵤ₀. Start with σᵢⱼ negative exactly when j=i+1. Then normalize signs to positive on a fixed spanning tree and quotient by pin-preserving symmetries. For T count balanced components b(T), including isolates but not the pin component if the pin is selected. Use dual rank R(S)=|S|−b(E∖S).",
    "progress_signal": "The all-positive signing gives the unsigned cographic control with a dual loop; use cl(∅) as the lattice bottom. Test the cyclic signing next. A deficient squarefree count must be accompanied by the actual signing and bottom-to-top H*, not just an interval polynomial."
  }
]
