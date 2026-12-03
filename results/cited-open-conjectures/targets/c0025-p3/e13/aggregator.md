[
  {
    "idea": "Test Sp₄(4) on minus-type quadratic forms, then Sp₆(4) and Sp₈(4) on both signs.",
    "why": "The degree-120 minus action is the cheapest unresolved test near the binary symplectic examples. The degree-136 plus action supplies an exact calibration, not a result for the other sign.",
    "compute": "Fix a form Q of the chosen sign, with polar form B and stabilizer H=O(Q). For each H-class representative h, count f(h)=#{v in ker(h−I) : Tr₄/₂(Q(v))=0}. These are exactly the fixed refinements Q+B(·,v)² of that sign. Compute δ=1−Σ_h 1/(|C_H(h)|f(h)).",
    "progress_signal": "Recover 3263/8160 for Sp₄(4) plus, then produce the minus-sign histogram. A histogram giving 325D<89|G| would certify a counterexample. None is presently certified; the evidence supports the bound, not a general proof."
  },
  {
    "idea": "Screen A_ab on unordered partitions into b≥4 blocks of size a.",
    "why": "Integer partitions suffice; neither group elements nor point stabilizers need to be enumerated. The proposed seeds can already be excluded, so larger pairs are the useful targets.",
    "compute": "For each partition of b, and each occurrence of a part r, choose a partition of a and multiply all its parts by r. Pool the lengths to obtain exactly the cycle types that fix a block system. Sum n!/∏ᵢ(i^{mᵢ}mᵢ!) over unmarked even types, n=ab. Both halves of a split alternating class have the same verdict.",
    "progress_signal": "At (3,4), cycles of lengths 7 and 11 are impossible in the stabilizer and give disjoint mass 1/7+2/11=25/77. At (4,4), lengths 11, 13 and 15 give 1/11+1/13+2/15. Both exceed 89/325. Apply this long-cycle screen before computing the full sum."
  },
  {
    "idea": "Test F₄(2) on cosets of the full Ree subgroup ²F₄(2), merging the outer-involution proposals.",
    "why": "The Tits equality does not decide this action: here the full Ree group is the stabilizer. Testing orders and moved classes first avoids constructing the 92,123,136 points.",
    "compute": "Let G=F₄(q), q=2 or 8, and let σ be the Ree endomorphism restricted to G. In A=G⋊⟨σ⟩ all outer involutions are G-conjugate by Lang–Steinberg. Discard G-classes moved by σ or of orders absent from ²F₄(q). For each unresolved representative x, a Sylow 2-subgroup of C_A(x) contains an outer involution exactly when x fixes a point. Sum [G:C_G(x)] over missed classes.",
    "progress_signal": "A missed-class list at q=2 gives the exact certificate. Do not equate σ-stability with a hit: an outer centralizer element of order four is insufficient. At q=8, try the cheaper semisimple-mass screen before any centralizer computation."
  },
  {
    "idea": "Test F₄(2) on cosets of the long-root normalizer Ω₈⁺(2):S₃.",
    "why": "This is distinct from the Ree action. Triality can add hits from both transpositions and 3-cycles, so testing Ω₈⁺(2) alone can overstate δ.",
    "compute": "Put K=Ω₈⁺(2). First sum ambient class masses for orders absent from K:S₃. If that does not exclude the action, enumerate K-conjugacy orbits in K, Kτ and Kρ for complement lifts of a transposition and a 3-cycle. Fuse representatives by actual F₄(2)-conjugacy and deduplicate the hits.",
    "progress_signal": "The order-32 classes must be missed. The decisive quantity is the reciprocal-centralizer sum over all missed ambient classes, not their number."
  },
  {
    "idea": "Close the proposed PSU₉(2) cubic-field action by an order screen before doing any semilinear fusion.",
    "why": "Meeting order 57 is not enough. The full stabilizer U₃(8)⋊C₃ has neither 11 nor 43 as a prime divisor.",
    "compute": "For d=5,7, a length-d orbit of α↦α⁻² has torus order Q_d=2ᵈ+1. There are (Q_d−3)/d such orbits, all carrying order divisible by 11 or 43 respectively. Each has mass 1/Q_d in SU₉(2): the positive-dimensional complement realizes all determinants. The two events are disjoint since 5+7>9, and the projective center removes neither prime.",
    "progress_signal": "The missed mass is at least 6/33+18/129=152/473>89/325. This excludes the action even with both nontrivial field-automorphism cosets included."
  },
  {
    "idea": "Merge the PSU₂ₘ(q) unordered orthogonal decomposition proposals; a primary-component screen excludes the family for m≥2.",
    "why": "A component of dimension d>m that cannot split orthogonally rules out preserving both halves. To rule out exchanging them as well, use the Jordan blocks in even characteristic and negation of the eigenvalues in odd characteristic.",
    "compute": "Put Q_d=qᵈ−(−1)ᵈ. For m<d<2m, a length-d orbit under α↦α⁻ᑫ occurs with multiplicity one and contributes mass 1/Q_d, since the complement realizes every determinant. A swap in characteristic two has only even Jordan block sizes. In odd characteristic the unique large orbit must be stable under negation; this requires even d and α raised to (−q)^(d/2) equal to −α. Thus a disjoint missed mass for each d is at least (Q_d−Σ_{prime p|d}Q_{d/p}−εQ_{d/2})/(dQ_d), omitting the last term unless q is odd and d even.",
    "progress_signal": "For d≥4 the displayed bound is at least 2/(3d): substitute for d=4 through 7; thereafter, with r=⌊d/2⌋, the discarded numerator is at most 4qʳ+1≤Q_d/3. Summing gives δ≥4(m−1)/(9m)≥8/27 for m≥3. For m=2, the d=3 term alone gives ≥2/7 for q≥3; at q=2 the exact swap-inclusive value is 439/720."
  },
  {
    "idea": "Close the proposed affine-structure restrictions A₃₁/GL₅(2) and A₆₃/GL₆(2) by long cycles.",
    "why": "A cycle longer than half the degree gives a disjoint order obstruction. For these parameters that is already decisive, without resolving any split alternating classes.",
    "compute": "For n=2ᵈ−1 and n/2<k≤n−2, the proportion of A_n containing a k-cycle is exactly 1/k: the remaining letters realize both parities equally. Sum this over lengths impossible for GL_d(2).",
    "progress_signal": "At d=5, lengths 16,17,19,22,23,26 give reciprocal sum >3/10; the largest possible 2-power order is 8, and the other lengths require absent primes. At d=6, 18 lengths from 32 through 61 have a prime factor outside {2,3,5,7,31}, giving at least 18/61. Both exclude a violation."
  },
  {
    "idea": "Close odd-field PSLₙ(q) projective-point actions uniformly for n≥4 rather than scanning determinant-sensitive parameters.",
    "why": "The degree-three truncation of eigenspace Möbius inversion is a lower bound and never reaches the term where conditioning on determinant one matters.",
    "compute": "For scalar eigenspace dimensions e_λ, truncate ∏_λ∏_{j=0}^{e_λ−1}(1−qʲz) through degree three and evaluate at z=1. This is 1 without an eigenline and nonpositive otherwise, by removing one factor 1−z. Its mean for n>3 equals the no-eigenline proportion in GL₃(q), where no eigenline means irreducibility.",
    "progress_signal": "δ≥q(q+1)/(3(q²+q+1))≥4/13>89/325 for odd q. Full determinant-conditioned inversion gives the check δ=101/320 at (n,q)=(4,3)."
  },
  {
    "idea": "Close both PSU₃(q) line actions for q≡2 mod 3, q≥5, with the same irreducible-torus certificate.",
    "why": "Irreducible elements miss both isotropic and nonsingular lines, even though the two exact proportions differ.",
    "compute": "The determinant-one irreducible torus has order T=q²−q+1. Remove its three scalars and divide by the normalizer factor three: the common missed mass is (T−3)/(3T). Central scalars act trivially on both point sets.",
    "progress_signal": "The common lower bound is at least 2/7>89/325. At q=5 the exact proportions are 25/63 on isotropic lines and 71/175 on nonsingular lines."
  },
  {
    "idea": "Close the even-field G₂(q) six-dimensional projective-point action using only two Weyl torus types.",
    "why": "The two 3-cycle types already suffice for all simple parameters q≥4; the other four types are needed only for an exact value of δ.",
    "compute": "The two tori have orders q²+q+1 and q²−q+1 and Weyl weights 1/6 each. In the first, a field eigenvalue forces all three cyclic eigenvalues equal, leaving at most three torus elements. In the inverted type it forces an eigenvalue equal to its inverse, leaving only the identity. Torus weighting counts mixed elements as well, since the eigenline test depends only on the semisimple part.",
    "progress_signal": "δ≥((1−3/(q²+q+1))+(1−1/(q²−q+1)))/6≥27/91>89/325. The full six-type calculation at q=4 gives 1221/2275."
  }
]
