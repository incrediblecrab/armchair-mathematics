{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The S₅ cutoff also gives a tractable exhaustive test for G(2,4): only 35 residue-profile/level pairs can contribute, for all row counts combined. This reaches mixed-parity Schur types not covered by the cubic-mark results.",
  "hypothesis": {
    "idea": "Test whether any row Schur type for G(2,4) loses a classical harmonic at formal q. Start with mixed residues, λ₁ ≥ 6, and a nonzero classical kernel: these blocks can see an order-six deletion.",
    "why": "Write zⱼ=u·Xⱼ. Modulo the invariant ideal, ∏ⱼ(1−tzⱼ²)=1, so hᵢ(zᵢ²,…,z₄²)=0 by taking the tⁱ coefficient of the reciprocal suffix product. Taking coefficients in u reduces every degree-2i monomial in column i to smaller degree there, preserving column parities and earlier columns. Thus for column totals rᵢ+2bᵢ the quotient is spanned with bᵢ≤i−1. Above B=Σbᵢ=6 the classical kernel vanishes, hence so does the formal kernel.",
    "compute": "For a=0,…,4 odd columns and B=0,…,6, enumerate λ of size a+2B and length ≤4. On each highest-weight tableau block of the fixed parity, stack all positive even-degree terms of Xⱼ→Xⱼ+Y, summed over j with weight 1+qh for residual column degree h. Compute the exact classical rank R; skip full-column-rank blocks. A nonzero (R+1)-minor modulo a prime at integer q certifies a counterexample: report the parity, λ, R, and minor. For ties use the exact lift test, not sampled ranks, before claiming equality."
  }
}
