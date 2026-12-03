{
  "action": "deepen",
  "direction": "P",
  "reason": "The ternary example obstructs selecting invariant cuts on a fixed exhaustion. Try cancelling the moments ⟨y,T^k x⟩ directly instead. This targets arbitrary T and makes the cost of retaining two nonzero witnesses explicit. Neither Lean answer is established.",
  "hypothesis": {
    "idea": "For a finite degree bound n, measure the residual p ↦ ⟨y,p(T)x⟩ by its dual norm b_n on polynomials of degree ≤ n with the essential operator seminorm ‖p(T)‖ess. Test whether a fresh vector pair u,v can cancel that residual to prescribed accuracy with ‖u‖²+‖v‖² ≤ 2b_n+ε.",
    "why": "Choose u perpendicular to all previous x-increments and to (T*)^k y, and v perpendicular to all previous y-increments and to T^k x, for k ≤ n. The mixed terms then vanish exactly and the initial pins survive. If squared correction costs are summable along growing blocks and block errors tend to zero, the two orthogonal series converge in norm to nonzero x∞,y∞ with y∞ perpendicular to every T^k x∞. The closed orbit of x∞ is then proper.",
    "compute": "First prove the finite-block correction for finite b_n using Hahn–Banach in the Calkin algebra and a two-by-two matrix vector-state approximation off the prescribed finite spans. Then test the missing estimate on the ternary operator: after correcting degrees below 3^m, use the three-block return formula to bound the residual dual norm through degree 3^(m+1)−1. Seek a summable bound, or a lower bound showing why these corrections cannot be iterated. Finite-block approximation alone gives neither."
  }
}
