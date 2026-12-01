[
  {
    "id": "H1",
    "idea": "Test truncations of direct sums of long lines: M = Trunc_r(⊕ᵢ U_{2,mᵢ}), with 5 ≤ k ≤ 10 lines, r ∈ {2k−2, 2k−1}, and independently variable mᵢ ≥ 2. Look first at limits where only some lines grow.",
    "why": "Truncation couples the lines by a global rank cap. Making j lines very long favors flags that visit an atom in every one of those factors. Their limiting gamma polynomial can be tested directly, without guessing how large the lines must be.",
    "compute": "Write H*(x) = (1+x)^(r−1) G(x/(1+x)²). G is symmetric and multi-affine in the mᵢ: a chain selects at most one distinct atom per line, and Theorem 4.9 is linear in flag counts. Compute P_j = G with j sizes equal to 3 and the rest 2, using Propositions 4.6–4.7 grouped by the numbers of factors at bottom, atom, and top for each size. Form C_j = Σ_{i=0}^j (−1)^(j−i) binom(j,i) P_i. Then G = Σ_{S⊆[k]} C_|S| ∏_{i∈S}(mᵢ−2).",
    "progress_signal": "If C_j has a nonreal zero, set j sizes to 2+t and the rest to 2. The normalized polynomial t^(−j)G converges to C_j, so doubling integer t must eventually yield a finite witness. Report its sizes, exact H*, and square-free Sturm certificate. Conversely, common alternating signs for the C_j, allowing weak signs if C_0 is strict, can certify every size vector at that (k,r)."
  },
  {
    "id": "H2",
    "idea": "Test binary vector matroids on quadratic level sets. Use columns (x,y,u) ≠ 0 with Q(x,y) = c, where Q is Σᵢ xᵢyᵢ or Σᵢ xᵢyᵢ+x₁+y₁, c ∈ {0,1}, x,y ∈ F₂ʰ, and u ∈ F₂ᵗ. Take 2 ≤ h ≤ 6, 0 ≤ t ≤ 3, and 7 ≤ 2h+t ≤ 14.",
    "why": "The zero level contains whole totally singular subspaces, including the radical; the one level omits every radical point but contains entire affine fibers. Switching levels therefore changes which subspaces are spanned at several ranks, not merely the multiplicity of one kind of hyperplane.",
    "compute": "Group ambient subspaces by the isometry type of the restricted quadratic form. For one representative of each type, enumerate its hyperplanes by nonzero linear functionals. Count downward walks of length d and divide by ∏_{i=1}^d(2^i−1) to obtain subspace multiplicities. Only then keep endpoint types S for which the selected columns in S span S; filtering intermediate subspaces earlier would miscount. Apply Propositions 4.6–4.7 to this table to obtain exact H* and G.",
    "progress_signal": "A square-free factor of G with fewer real roots than its degree gives a witness: retain (h,t,Q,c), publish H*, and cross-check its coefficients by Theorem 4.9. If all pass, intersect the isolated root gaps at each fixed rank to determine whether the same rational cuts work even when the entire radical is removed."
  },
  {
    "id": "H3",
    "idea": "Test rank-8 frame matroids of gain-labeled K₄,₄. Orient edges left to right and use the dihedral group ⟨a,b | a²=b²=(ab)^m=1⟩. Label row 0 and column 0 by 1. In the remaining 3×3 array put a on the diagonal and independently put 1 or b in each off-diagonal cell.",
    "why": "With all six b labels present, an alternating square has gain (ab)² and an alternating hexagon has gain (ab)³. Moving from m=2 to m=3 destroys the square dependency but creates the hexagon dependency. These overlapping changes go in opposite directions, unlike adding a single relaxation polynomial.",
    "compute": "Test all 64 masks up to simultaneous index permutations and transposition. Only m=2,3,4 are needed: a simple cycle uses at most six nonidentity labels, so any reduced rotation is (ab)^j with |j| ≤ 3, and all m ≥ 4 give the same balanced cycles. For each edge subset X compute rank as 8 minus the number of components in which every cycle has identity gain, counting isolates. Extract flats from the rank table and compute the cubic G by flag inversion.",
    "progress_signal": "A negative cubic discriminant gives an exact nonreal-root certificate. Report the mask, m, integer discriminant, and H*(x) = (1+x)^7 G(x/(1+x)²), independently checked by flat recursion. If all masks pass, the cycle-length bound excludes this family for every integer m ≥ 2, adding parameter-wide evidence to the current evidence favoring the conjecture."
  }
]
