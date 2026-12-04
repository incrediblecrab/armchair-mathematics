{
  "action": "deepen",
  "reason": "The bound in terms of operator norm loses a factor of √n on even one order-one eigenvalue. Target a single flat spectral direction plus a high-rank residual. There is a way to freeze the spike exactly while retaining independent signs for the residual; it does not require the two quadratic forms to be independent.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove sup_t I(sign(q−t)) = O_K(√n) for q(x) = λ(Σᵢxᵢ)²/n + xᵀHx/2, with |λ| ≤ 1, H symmetric and zero-diagonal, ‖H‖F² = 2, and ‖H‖op ≤ K/√n.",
    "why": "For edge i, randomly pair the other coordinates, revealing any unmatched bit. Reveal which pairs agree and the common sign of each agreeing pair. Every opposite pair contributes zero to the coordinate sum and retains an independent fair orientation. Thus the spike's midpoint is fixed, its edge half-increment has expected absolute value O(1/√n), and the residual midpoint is an affine quadratic in independent signs with quadratic matrix of operator norm O(K/√n).",
    "compute": "First prove that the off-diagonal squared Frobenius norm after this random compression exceeds an absolute constant except with probability O_K(1/√n). Compute its mean over the matching and pair statuses, then bound its variance using matching switches and the row-energy bound K²/n. On good restrictions extend the clipped exchangeable-pair estimate to the affine quadratic: resampling gives drift proportional to 2Q₂+Q₁, and symmetry gives E|a+Y| ≥ E|Y| for each centered gradient component Y. Average the new linear-term costs in L² rather than taking their maximum, to avoid a logarithmic loss."
  }
}
