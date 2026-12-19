[
  {
    "idea": "An asymmetric tree at n=21, the first unresolved order, may beat the comets without resembling any of the five tested families.",
    "why": "The closest reported challenger occurs at this order, although it still loses by more than 9/4. All 2,144,505 nonisomorphic trees can be searched without assuming where their hubs or spectral centers lie.",
    "compute": "Shard nauty's gentreeg 21 output and skip the comets. First certify g(C(5,11)) < 1/512 by Sturm counts. For each tree, try a dyadic x in its estimated top gap. If exact tree inertia counts exactly one eigenvalue above x and exactly one above x+1/512, the tree loses. Only inconclusive cases need multiplicity-aware isolation of both top roots and comparison with all ten comets.",
    "progress_signal": "Either return an edge list and a rational gap upper bound below all ten comet lower bounds, or certify the entire order n=21. An equal gap is not a counterexample."
  },
  {
    "idea": "Two nonisomorphic branches of different orders but exactly equal spectral radius may produce a vertex-centered counterexample. A concrete n=22 seed pairs K1,7 with a tree whose center has two children bearing five leaves each; both radii are √7.",
    "why": "Join a new vertex to one chosen vertex in each branch. Deleting it leaves two copies of the same top eigenvalue β, so interlacing pins λ₂ to β exactly. The attachment vertices can then be chosen to minimize λ₁ without moving λ₂; the branches need not be mirror images.",
    "compute": "Generate unrooted trees of orders 6–14. Group them by exact Perron root above 2 using the irreducible factor and isolating interval. Pair unequal orders with total joined order 22–28. For branches A,B and attachments a,b, set F(z)=z−χ_(A−a)(z)/χ_A(z)−χ_(B−b)(z)/χ_B(z). Above β, F increases through zero at λ₁. At any test point β+u, maximize F by minimizing the two resolvent ratios independently over attachment vertices.",
    "progress_signal": "Take rational u below every same-order comet gap. A positive exact sign F(β+u) certifies a counterexample with just the two branch descriptions and attachment labels. Conversely, a nonpositive maximum with u above one comet gap excludes every attachment for that pair."
  },
  {
    "idea": "Three unequal star-tipped arms at a Y-junction may yield a small gap by moving λ₂ toward λ₁, rather than pinning λ₂ by symmetry.",
    "why": "Require the three detached arm radii to satisfy r₁>r₂>r₃>2. Each arm is a broom with at most one eigenvalue above 2. The joined tree then has λ₁ above r₁ and λ₂ strictly between r₂ and r₁. A third arm with radius just below r₂ can affect these two roots differently; this mechanism is absent from the equal-arm crown sweep.",
    "compute": "Use arms with t=1–8 edges from junction to hub and k=3–7 leaves at the hub. There are only 9,880 unordered triples of distinct arm types before filtering by radii and n=1+Σ(t+k)≥21. For detached arms Bᵢ with attachment vertices aᵢ, bisect the two indicated roots of z−Σχ_(Bᵢ−aᵢ)(z)/χ_Bᵢ(z) using exact rational signs and isolated poles. Cache the 40 arm polynomials and the same-order comet bounds.",
    "progress_signal": "Record the arm triples and certified gap ratios. A ratio upper bound below 9/4 improves the reported near-miss; only an upper bound below 1 against the minimum of all same-order comet gaps refutes the conjecture."
  }
]
