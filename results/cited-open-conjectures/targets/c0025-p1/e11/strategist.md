[
  {
    "idea": "Test G₂(q) on each of the two orbits of nonsingular lines in the 7-dimensional trace-zero split octonions, for q = 3, 5, 7.",
    "why": "Every element has eigenvalue 1, but a fixed line must have the prescribed norm square class. The stabilizers are SL₃(q):2 and SU₃(q):2; the outer coset can fix a line by negating it. These actions are distinct from both G₂(4)/J₂ and the full orthogonal-group line actions.",
    "compute": "For each line stabilizer H, enumerate H-class representatives h and sizes k_h. Compute f(h), the number of lines of the chosen norm type in ker(h−I) and ker(h+I) combined, using the restricted quadratic forms even when degenerate. Then δ = 1 − Σ_h k_h/(|H|f(h)). This counts exactly: each ambient class meeting H contributes its G-class proportion to the sum after division by f(h). No G₂ class fusion is needed.",
    "progress_signal": "The rows (k_h,f(h)) give six independently checkable rational values. Start at q = 3, where direct fixed-point counts on the two orbits of sizes 351 and 378 also check the norm-type assignment."
  },
  {
    "idea": "Test E₇(2)/P₇, the maximal parabolic corresponding to the 56 minuscule weights.",
    "why": "At q = 2, a nonregular semisimple element can occur in several rational torus types. It only needs one occurrence in the E₆ Levi to fix a parabolic. Counting Weyl elements that miss all 56 weights would overlook that possibility.",
    "compute": "For each of the 60 Weyl class representatives w, enumerate the rational torus T_w using Smith normal form and reduce its elements to semisimple class labels in the affine alcove. Mark a label if it occurs for any w fixing a minuscule weight, equivalently in a torus of the Levi. Sum |unmarked elements of T_w|/(|T_w|·|C_W(w)|) over all w. This is the full δ: for a marked semisimple part s, the centralizer parabolic contains a Sylow 2-subgroup of C_G(s), so every unipotent part fixes some such parabolic. The enumeration visits at most 60·3⁷ torus elements.",
    "progress_signal": "Recover all 128 semisimple labels and total unrestricted weight 1. The marked and unmarked weights must be complements; compare the exact unmarked weight, not the fraction of unmarked labels, with 89/325."
  },
  {
    "idea": "Test A_(a²) on partitions into a unlabeled blocks of size a, for a = 5, 6, 7.",
    "why": "Unlike a subset stabilizer or the affine stabilizers already tested, a wreath-product stabilizer can fix a partition while moving every block. For example, a permutation of five blocks of type (2,3) admits both doubled and tripled cycle lengths in the same element.",
    "compute": "For each partition (d₁,…,d_r) of a describing the block permutation, choose a partition λ_i of a for the cycle product around each block cycle. Mark the ambient cycle type obtained by concatenating d_i·λ_i, multiplying every part by d_i. This gives exactly the covered types. For each unmarked even type λ of n = a², sum 2/z_λ, where z_λ = ∏_j j^(m_j)m_j!. Both halves of a split alternating class have the same fixed-partition status because relabeling preserves the domain.",
    "progress_signal": "Verify that all even-type weights sum to 1, then report the integer gap 325D − 89|A_n| for each degree, where D is the full derangement count. A negative gap certifies a counterexample; three nonnegative gaps exclude these actions without changing the open status of the bound."
  }
]
