[
  {
    "idea": "Test the Tits group T = ²F₄(2)′ on T/PSL₂(25), of degree 2304.",
    "why": "This is the cheapest direct comparison with equality: the parent group is unchanged, so only classes that switch from fixer to derangement or vice versa matter. The known equality favors the bound but does not settle this action.",
    "compute": "First sum the T-class sizes at orders not dividing 5, 12, or 13; PSL₂(25) contains none of them. If that screen does not exclude the action, compute the stabilizer fusion or test class representatives on the 2304 cosets. Let R count old line derangements that now fix a coset, and L count old line fixers that now derange.",
    "progress_signal": "Publish the switched classes and their size sums. The new derangement count is exactly 4,921,344 − R + L, so R > L is necessary and sufficient for a counterexample."
  },
  {
    "idea": "Test both G₂(4) actions on quadratic refinements in one class scan.",
    "why": "The F₄ and binary trace constructions describe the same two actions, not four candidates. G₂(4) is now the acting group, so neither the symplectic bounds nor the Suz/G₂(4) calculation excludes it.",
    "compute": "On the natural F₄⁶ module take Q₀(x,y) = Σxᵢyᵢ with polar form B. Enumerate Qₐ(v) = Q₀(v) + B(v,a)², separating types by Tr(Q₀(a)). For each G₂(4)-class representative g, test Qₐ(gv) = Qₐ(v) on six basis vectors; the difference has zero polar form, so this test is exact. For each type sum the sizes of classes fixing no refinement.",
    "progress_signal": "Verify generator-orbit sizes 2080 and 2016, then publish the two zero-class lists. Either derangement count strictly below 68,898,816 refutes the bound."
  },
  {
    "idea": "Test split E₆(2)/F₄(2) on norm-one elements of the split Albert algebra.",
    "why": "This is the strongest merged exceptional-group proposal: it tests a nonparabolic stabilizer and has two exact computation routes, neither requiring the degree-64,884,736 permutation representation.",
    "compute": "Screen parent classes of orders absent from F₄(2), starting with multiples of 31 or 73. For a survivor, take one representative h per F₄(2)-class and count fₕ = #{v ∈ ker(h−I) : N(v)=1}. The covered proportion is S = Σₕ 1/(|C_H(h)|fₕ). Alternatively, for each parent class test the Albert cubic on sums of at most three distinct fixed-space basis vectors: these values determine whether its Boolean restriction vanishes identically.",
    "progress_signal": "The stabilizer calculation must give f₁ = 64,884,736 and every fₕ > 0. The rows (|C_H(h)|, fₕ), with multiplicities, certify a counterexample exactly when 325S > 236."
  },
  {
    "idea": "Test PSU₁₂(2) on nondegenerate Hermitian planes by unitary class enumeration.",
    "why": "Elementary divisors decide fixation without constructing the action. Rank 6 is already excluded by 25/77. Rank 9 can also be screened out, leaving rank 12 as the useful proposed parameter.",
    "compute": "Enumerate determinant-one classes of the full unitary group U₁₂(2). A nondegenerate plane splits off exactly when there is a size-2 block at a scalar eigenvalue or at least two scalar singleton blocks in total. Over the remaining classes sum δ = 3Σ 1/|C_U(g)|; the factor 3 conditions on determinant one, and central scalars fix every plane.",
    "progress_signal": "At rank 9, disjoint types with a 19-divisible 9-block, a 17-divisible 8-block, or a 7-divisible 6-block with regular-unipotent-times-scalar or irreducible 3-dimensional complement give 2/19 + 2/17 + (1/7)(1/4 + 2/9) > 89/325. At rank 12, publish the retained elementary-divisor types and their exact mass."
  },
  {
    "idea": "Test binary orthogonal groups on compatible F₄ structures, in increasing rank m = 3, 4, 5, 6.",
    "why": "Fixing a field structure means normalizing a scalar subgroup, not fixing a nonsingular vector. Stabilizer-side fusion is relatively cheap at the first ranks, but conjugacy must be tested in the simple orthogonal group.",
    "compute": "On F₄ᵐ take Q(x)=Σxᵢ³, J(x)=ωx with ω of order 3, and G=Ω(Q) acting on the conjugates of ⟨J⟩. The stabilizer is Uₘ(2) for odd m; for even m include coordinate Frobenius, which exchanges J and J². Fuse its class representatives using binary isometries T with rank(T−I) even. Sum S = Σ 1/|C_G(h)| once per distinct covered G-class.",
    "progress_signal": "Publish the fused image and its parent centralizers. The threshold is 325S > 236; counting a class twice or fusing only in the full orthogonal group does not certify it."
  },
  {
    "idea": "Screen E₇(2) on unordered opposite pairs of P₇ vertices before attempting the full minuscule-module test.",
    "why": "The Weyl action motivates the candidate but gives no group-level certificate. This is the highest-cost proposal, so an absent-order screen against the unordered-pair stabilizer should come first.",
    "compute": "If the order screen survives, let X be the highest-weight vector orbit in the binary 56-dimensional module and B its invariant alternating form. For each parent class representative g put X₁ = X ∩ ker(g−I) and X₂ = X ∩ ker(g²−I). A fixed opposite pair exists exactly when B(x,y)=1 for some x,y ∈ X₁, or B(x,gx)=1 for some x ∈ X₂.",
    "progress_signal": "Record pointwise-fixed and exchanged pairs separately. Sum class sizes only where both tests fail; the resulting D must satisfy 325D−89|E₇(2)| < 0 to overturn the bound."
  }
]
