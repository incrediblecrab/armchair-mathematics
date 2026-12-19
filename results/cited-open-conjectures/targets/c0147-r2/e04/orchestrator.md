{
  "action": "synth",
  "reason": "The certified k=3,4,5 results already determine every signed layer for μ=(3,3,2,2,1,1). For μ=(4,3,3,2,1), one additional k=2 computation of degree 64 suffices. Neither proposed high-degree specialization is needed.",
  "hypothesis": {
    "idea": "Test whether every Schur coefficient for these two shapes is nonnegative for all k by reconstructing the bivariate coefficients and applying the earlier band/gap certificate.",
    "why": "Let B(q,t)=[sλ]Jμ. Knowing B(q,q^k) gives B modulo q^k−t. For distinct k these moduli are pairwise coprime in Q(t)[q], so their residues uniquely determine B whenever the sum of the k values exceeds deg_q B. For the first shape, 3+4+5=12>8; for the second, 2+3+4+5=14>13.",
    "compute": "Certify the second shape at k=2 by the full Gram residual identity. For each target, multiply each certified Fλ by (1−q)^n, reduce modulo q^k−t, and reconstruct B by polynomial CRT. Check integral layers and re-specialize to verify the residues. For A=Σarm, test k≤A by exact division and k>A by the band/gap forward-difference test. If a forward difference is negative, inspect that band for an actual negative coefficient; only a verified tuple (μ,λ,k,d) with [q^d]Fλ<0 refutes the conjecture."
  }
}
