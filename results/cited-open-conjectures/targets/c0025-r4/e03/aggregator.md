[
  {
    "idea": "Test the degree-1755 point action of the Tits group first, then the same Suzuki-Levi parabolic in ²F₄(q), q=2^(2m+1) ≥ 8.",
    "why": "This changes the stabilizer, not the group, in the known equality example. The degree-2925 line action does not decide the point action, and the first test needs only one permutation-character row.",
    "compute": "At q=2, sum the sizes of exactly the Tits classes on which the degree-1755 coset character is zero. For q≥8, let W=W(F₄), J=⟨s₂,s₃⟩, T_w=ker(wF−1) on the algebraic torus, and U=⋃_{x∈W,v∈J}xT_v. Compute δ=(1/1152)Σ_w |T_w∖U|/|T_w| by Smith normal forms on intersections. The Levi test counts mixed elements too: a rational parabolic containing the semisimple part meets its connected centralizer in a subgroup containing a Sylow 2-subgroup.",
    "progress_signal": "At q=2, retain the zero-class labels and their total size D. A counterexample requires D≤4,921,343; D=4,921,344 is equality. No supplied proposal has a certified violation, and the completed tests support the bound without proving it."
  },
  {
    "idea": "Test ³D₄(q) on its involutions for odd q, starting at q=3.",
    "why": "This is the cheapest exceptional-family test: the involutions form one conjugacy class, and an element fixes one exactly when its centralizer has even order. No subgroup fusion or permutation representation is needed.",
    "compute": "For each generic class family i with multiplicity M_i(q) and centralizer order c_i(q), sum M_i(q)/c_i(q) precisely when c_i(q) is odd. Include mixed and unipotent families and respect the table's congruence conditions. Check that the unrestricted sum is 1.",
    "progress_signal": "At q=3 the order-73 classes contribute 18/73. This is a subtotal, not a candidate. The complete odd-centralizer sum gives δ directly and decides the sign of 325D−89|G| for D=|G|δ."
  },
  {
    "idea": "Screen Co₁ with stabilizers Co₂, Co₃, and 2¹¹:M₂₄ in one pass.",
    "why": "These are three untested actions, not the logged actions with Co₂ or Co₃ as acting group. A documented fusion can decide each immediately; one Leech-lattice computation provides a fallback for all three.",
    "compute": "For each specified embedding, sum the Co₁ class sizes outside its fusion image. Alternatively, for each class representative on Λ/2Λ put E=ker(g−I). Count the norm-4 residues in E as a, and the vectors in E with Q(x)=(x,x)/2 mod 2 equal to 1 as b. The three fixed-point counts, in stabilizer order, are a, b, and |E|−1−a−b.",
    "progress_signal": "Retain three separate zero-class lists and totals. Missing element orders can exclude an action early if their class mass reaches 89/325; a smaller mass requires completing the fusion or fixed-point count."
  },
  {
    "idea": "Scan PSL_d(q) on 2-planes, concentrating on d≥6.",
    "why": "The projective-point exclusion does not transfer, but the first two dimensions can be removed cheaply. At d=4, factor pattern (3,1) alone contributes (q³−q)/(3(q³−1))≥2/7. At d=5, patterns (4,1) and (5) give exactly q²/(4(q²+1))+(T−gcd(5,q−1))/(5T), where T=(q⁵−1)/(q−1)≥31. This is at least 57/155.",
    "compute": "A matrix deranges iff it has no irreducible quadratic factor and its linear factors have total multiplicity at most one. For each r dividing h=gcd(d,q−1), set c_r(0)=1. With s=gcd(j,2), set B_r(j)=(q^s−1)/(q^j−1) if r divides j/s, and 0 otherwise. Compute c_r(k)=−Σ_{j=1}^k B_r(j)c_r(k−j)/k. The determinant-one cycle index gives δ=2Σ_{k=0}^{d−1}c₁(k)+Σ_{r|h}φ(r)c_r(d).",
    "progress_signal": "A first exact check at (d,q)=(6,2) is δ=1/7+25/441+6/31=5374/13671, from patterns (6), (3,3), and (5,1). Next, (6,3) tests a nontrivial determinant filter. Each parameter costs O(d²) rational operations per divisor of h."
  },
  {
    "idea": "Test split E₆(q) on the node-1 parabolic P₁ for prime powers q<181, starting with the degree-139503 action at q=2.",
    "why": "This untested rank-three action has a finite parameter queue. The 23,744 deranging Weyl elements out of 51,840 give the regular-semisimple lower bound (371/810)(1−72/(q−1)), already above 89/325 for q≥181. At small q, the Weyl proportion alone is not the answer.",
    "compute": "Let X be the weight lattice and Ω=W/W(D₅). For each Weyl class representative w, compute [X:(qI−w)X+ℤR] by Smith normal form and invert over w-stable vanishing-root sets to obtain exact stratum counts n_w(R). Use integral root spans, not their saturations. Retain a stratum iff w fixes no orbit of W_R=⟨s_α:α∈R⟩ on Ω setwise. Sum n_w(R)/(|C_W(w)|·|det(qI−w)|) over retained strata; rational-torus averaging includes the commuting unipotent parts.",
    "progress_signal": "For each w, all strata must sum to |det(qI−w)|. Reuse the root data across q, and retain the weighted strata and integer D=|E₆(q)|δ for any strict negative comparison."
  },
  {
    "idea": "Use one determinant-filtered computation for the two PSU_d(2) line actions: isotropic lines for 3|d, and nonsingular lines for 3|d or prime d≥5.",
    "why": "These are distinct from frames and from each other, but share the expensive part of the calculation. The simple seed cases are not close: isotropic d=6 gives 4453/10395; nonsingular d=5,6 give 5593/12672 and 1764737/3870720. The isotropic d=3 value is ineligible because the group is not simple.",
    "compute": "For a partition λ with multiplicities m_j, put c(λ)=2^(Σ_i(λ′_i)²)∏_j∏_{k=1}^{m_j}(1−(−2)^(−k)) and A(x)=Σ_λ x^|λ|/c(λ). For isotropic lines set B(x)=1+x/3: each scalar primary space must have dimension at most one. For nonsingular lines restrict A to m₁=0: a size-one block gives a nonsingular eigenline. In Q[t]/(t³−1), set S=1+(1+t+t²)x/(3(1−x)). For either action extract δ=3[x^d t⁰]S∏_{j=0}²(B(t^j x)/A(t^j x)).",
    "progress_signal": "Truncate once through d=9 to test nonsingular d=7 and both line types at d=9. Use the full coefficient: neither a prime-power subtotal nor a regular-semisimple subtotal certifies a violation."
  },
  {
    "idea": "Close the two remaining alternating partition proposals without a parameter scan: complementary halves in A₂ₖ and perfect matchings in A₂ₘ, for k,m≥4.",
    "why": "Both have uniform exclusions distinct from the logged subset result. For halves, the disjoint odd cycle lengths j>k prevent both preserving and exchanging halves; their total mass Σ_{odd j>k}^{2k−1}1/j+1/(2k−1) is at least 1/3. For matchings, exactly one fixed letter prevents a fixed matching; its probability equals the natural derangement proportion of A₂ₘ₋₁, at least 1/3 by 3-transitivity.",
    "compute": "For an exact value, sum 2/∏_j(j^{a_j}a_j!) over the qualifying even cycle types. For halves, retain types with an odd cycle and no submultiset of cycles totaling k letters. For matchings, retain types in which some odd length has odd multiplicity.",
    "progress_signal": "Neither family warrants further counterexample search: both lower bounds exceed 89/325 for every remaining parameter."
  }
]
