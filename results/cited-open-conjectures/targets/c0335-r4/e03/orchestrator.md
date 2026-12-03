{
  "action": "deepen",
  "reason": "The two-vacancy argument suggests a way to settle all last-level rearrangements at once. This targets the closest observed gaps without assuming that pairwise leaf moves remain favorable when three or more vacancies interact.",
  "hypothesis": {
    "idea": "For a perfect tree F and any fixed number m of bottom leaves to delete, deleting m consecutive leaves minimizes the distance spectral radius.",
    "why": "Let C be the packed survivor, z=ρ(C)<ρ(F), and R=(zI−D(F))⁻¹. On the bottom leaves, the tree distance-inverse formula gives zR=I−K, where K is the leaf block of 2(2I+zL)⁻¹ plus a nonnegative constant matrix and L is the Laplacian of F. If K_xy increases with the depth of the lowest common ancestor of x and y, packing nonnegative weights consecutively maximizes their K-Rayleigh numerator.",
    "compute": "Prove the kernel ordering by reflecting two child subtrees and applying the Dirichlet minimum principle. Then express the quadratic form as a nonnegative combination of squared weight sums over descendant blocks. Sorting the weights consecutively maximizes every block-scale sum simultaneously. For the packed deletion set P, complementary nullity and interlacing give λmax(K[P])=1. The rearrangement would imply λmax(K[S])≤1 for every m-leaf set S; use the complementary-minor sign to conclude ρ(F−S)≥z. If a step fails, test the failing configuration itself with exact quotient bounds."
  }
}
