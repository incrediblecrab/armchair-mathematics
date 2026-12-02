{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The two-leaf result suggests a stronger test than extending enumeration by one order: settle every placement of a partially filled last level, at every height and degree.",
  "hypothesis": {
    "idea": "Among trees obtained by deleting a fixed number of leaves from the last level of a full Δ-ary tree F, consecutive deletions minimize the distance spectral radius.",
    "why": "Let K(u,v) be the depth of the lowest common ancestor and z=ρ(C) for the consecutively pruned tree. On a deleted leaf set H, the block of (zI−D_F)⁻¹ equals B_H+c11ᵀ, where B_H is the corresponding block of (zI+2K)⁻¹ and c is independent of H. This follows because D_F+2K has rank at most two and leaves are symmetric. The comparison thus reduces to a scalar, 1ᵀB_H⁻¹1, without requiring the deleted leaves to be interchangeable.",
    "compute": "Prove that off-diagonal entries of B_H become more negative as the common ancestor gets deeper. Use 1ᵀB_H⁻¹1=max_y(2·1ᵀy−yᵀB_Hy): the optimizer is nonnegative, so sorting its weights onto consecutive leaves should increase the objective by maximizing squared subtree sums at every depth simultaneously. Use Schur-complement inertia at z to translate this into ρ(T)≥ρ(C). If a reversal appears, specify H and certify ρ(T)<ρ(C) with disjoint rational bounds from the two distance matrices."
  }
}
