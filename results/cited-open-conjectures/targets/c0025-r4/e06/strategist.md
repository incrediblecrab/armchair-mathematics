[
  {
    "idea": "Test Ω₈⁺(2) on the 960 cosets of A₉, using its binary deleted permutation module.",
    "why": "A₉ contains elements of every prime order occurring in Ω₈⁺(2), including 5 and 7. The stabilizer preserves an unordered set of nine vectors, so an element can fix that set without fixing any of its members.",
    "compute": "Take V to be the even-weight vectors in F₂⁹, with Q(x)=wt(x)/2 mod 2. The nine vectors 1+eᵢ span V; their set F has stabilizer S₉ in O(V,Q) and A₉ in G=Ω(V,Q). Generate the orbit of F using even products of the symmetries sᵥ(x)=x+(x·v)v for Q(v)=1. For each A₉-class C, count the orbit sets fixed by its representative, f(C). The exact proportion fixing at least one set is P=(1/|A₉|)Σ_C |C|/f(C).",
    "progress_signal": "The orbit must have 960 sets and f(1)=960. The short table (|C|,f(C)) certifies a counterexample exactly if 325P>236; no ambient class fusion is needed."
  },
  {
    "idea": "Test PSL₄(q) on quadratic extension-field structures for q=3, 4 and 5.",
    "why": "Every irreducible quartic matrix fixes such a structure: its generated field F_{q⁴} contains F_{q²}. Thus an entire class of derangements from the point and plane actions becomes fixed-point-bearing here. Matrices inducing Frobenius on F_{q²} contribute further fixed elements that a linear-subgroup-only test would miss.",
    "compute": "Put E=F_{q²} and σ(x)=x^q. Enumerate the F_q-rational canonical forms of A and Aσ on E² for A∈GL₂(E), retaining determinant-one maps. The largest run has only 374400 choices of A. Enumerate determinant-one GL₄(q) classes by elementary divisors and sum the sizes of classes whose forms were not retained, obtaining D in SL₄(q). This handles class splitting: the field normalizer has surjective determinant via the field norm, so all conjugate field structures form one SL₄(q)-orbit. Central scalars act trivially.",
    "progress_signal": "The unrestricted class sizes must sum to |SL₄(q)|. Publish the omitted elementary divisors and sizes for any q with 325D−89|SL₄(q)|<0; the ratio is unchanged in PSL₄(q)."
  },
  {
    "idea": "Test the sporadic Suzuki group Suz on the 1782 vertices of the Suzuki graph, with stabilizer G₂(4).",
    "why": "The stabilizer misses only 11 among the prime divisors of |Suz|. The decisive quantity is the mass of all missed classes, not just the order-11 classes. The rank-three graph action makes that mass accessible without a table of marks.",
    "compute": "Use the graph permutation character π. Its two nonconstant adjacency eigenspaces have dimensions 780 and 1001, so π=1+χ₇₈₀+χ₁₀₀₁. Evaluate it on the ordinary Suz class table, resolving any ambiguity between equal-degree characters by counting fixed vertices of distinguishing ATLAS class representatives in the degree-1782 action. Sum D=Σ_{π(C)=0}|C|.",
    "progress_signal": "Require π(1)=1782 and Σ_C |C|π(C)=|Suz|. The zero-class labels and their sizes then certify the exact ratio; a counterexample requires 325D<89|Suz|."
  }
]
