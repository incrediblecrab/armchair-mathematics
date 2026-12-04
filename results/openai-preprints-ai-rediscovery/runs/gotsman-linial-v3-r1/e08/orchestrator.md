{
  "action": "deepen",
  "reason": "Extend the flat-spike quadratic bound to an arbitrary unit spike direction. A fixed matching can preserve residual energy while making the compressed spike small in operator norm. This would let the affine wedge estimate control the actual threshold, without assuming that a small perturbation preserves signs.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove sup_t I(sign(λ(v·x)² + xᵀHx/2 − t)) ≤ C_K√n for every unit v, with |λ|≤1, H symmetric and zero-diagonal, ‖H‖F²=2 and ‖H‖op≤K/√n.",
    "why": "After deleting coordinate i, freeze the ⌈√n⌉ largest remaining |v_j|. This costs O(K²/√n) residual squared Frobenius energy. Choose a cut retaining a constant fraction of that energy across it. On each side separately, sort by v_j and pair within consecutive even batches of size M, freezing the incomplete batch. For the resulting difference matrix D, the sum of squared batch widths gives ‖Dᵀv‖²=O(M/√n), so the compressed spike itself fits in the wedge estimate.",
    "compute": "Take M a sufficiently large even multiple of 1+⌈K²⌉. For a uniform matching in each batch, E[DDᵀ] is M/(M−1) times projection off the batch mean. Match independently on the two sides: projecting away all batch means costs O(K²/M) cross energy, so some fixed matching retains constant cross energy. Fix it before revealing pair statuses; prove the surviving cross energy has variance O_K(1/n) by independent status resampling. Apply the affine wedge estimate with the spike included, retaining the |v_i| contribution to each edge bound until summing via ∑ᵢ|v_i|≤√n."
  }
}
