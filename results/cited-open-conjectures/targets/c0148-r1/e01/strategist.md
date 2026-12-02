[
  {
    "idea": "Test Schur coefficients just below a triple resonance: take k = −m, μ = (2m+2,m+1), and m = 2,3,4,5. Prioritize λ at or just below ν = (2m,m+1,2) in dominance order.",
    "why": "Three cells of μ satisfy arm = m(leg+1), so (1.1) forces the leading Schur coefficient to vanish. It does not force Jμ to vanish, since Pμ can have poles. The choice of ν is targeted: the triples (μ₁−2m,μ₂−m,μ₃) and (ν₁−2m,ν₂−m,ν₃) are reversals, so μ and ν have the same specialized three-variable Macdonald eigenvalue.",
    "compute": "Write n = |μ|, B = Σᵢ iμᵢ, and F = q^(mB)Jμ(x;q,q^(−m))/(q−1)^n. Compute (2.5) directly in three variables, avoiding poles. The rows of μ′ have length at most two: use a transfer table indexed by the previous signed row, monomial weight, and q-degree, since attacks, triples, and descents involve at most two adjacent rows. After exact division, extract [sλ]F as [x^(λ+(2,1,0))] F·(x₁−x₂)(x₁−x₃)(x₂−x₃). This recovers every Schur coefficient with at most three parts.",
    "progress_signal": "Record an explicit (μ,k,λ,d) and the negative integer [q^d sλ]F. No power of q can change that sign. A zero at λ = μ is expected and is not a hit."
  },
  {
    "idea": "Test whether a negative coefficient appears where a new t-degree first contributes at very large |k|. Start with μ = (3,3,2) and (4,3,1); each degree-eight computation can probe infinitely many k.",
    "why": "Put D = Σᵢ binom(μᵢ,2), the q-degree bound from maj in (2.5). For m > D, the numerator contributions from distinct t-degrees occupy disjoint q-degree intervals. A negative numerator term is not a certificate, but the normalized coefficient at each interval boundary is an exact polynomial in m, so there is no need to guess how large m should be.",
    "compute": "Compute A_b(q) = [t^b sλ]Jμ once for every λ using (2.3) and (2.4); in the power-sum basis the substitution X(1−t) multiplies pρ by ∏ᵢ(1−t^ρᵢ). For 1 ≤ h ≤ B and s = 0,1,2, extract [q^(hm+s)] from (−1)^n Σ_b q^(m(B−b))A_b(q)/(1−q)^n. For m > D the contributing numerator terms are fixed, and each contributes a binomial polynomial in m of degree at most n−1. Interpolate from m = D+1 through D+n, then use exact real-root isolation to find any negative interval containing an integer m > D.",
    "progress_signal": "A negative value at an explicit integer m gives k = −m and the exact offending degree d = hm+s. If none occurs, the result excludes those boundary degrees for every m > D for the tested shapes, not just the interpolation samples."
  },
  {
    "idea": "Look for a Schur coefficient that vanishes at q = 1 but is not identically zero, using μ = (3,3,2,1^r) for r = 0,1,2,3. This can detect mixed signs without predicting the offending degree.",
    "why": "A nonzero polynomial with nonnegative coefficients is strictly positive at 1, regardless of the q-shift. Thus [sλ]F(1) = 0 together with [sλ]F(2) ≠ 0 is an exact counterexample certificate. A strictly negative value at 1 suffices on its own.",
    "compute": "Let L(m) = [sλ]F(1). It has degree at most n in m: set q = 1+u and take [u^n] of the specialized integral-form numerator, using the regular limit in Section 7. Interpolate L from m = −j, 1 ≤ j ≤ n+1, where there are no singular Jack parameters. At each sample, (2.1) gives power-sum norms zρ·j^(−ℓ(ρ)); triangular orthogonalization gives the monic Pμ limit. Multiply its Schur coefficient by (−1)^n ∏_{c∈μ}(arm(c)+j(leg(c)+1)), from (1.1). Check L(m) for m = 1,…,2n; for every zero, evaluate the same Schur coefficient at q = 2 by (2.4).",
    "progress_signal": "Report (μ,−m,λ) with the exact negative L(m), or with the exact pair (L(m),[sλ]F(2)) = (0,a) for a ≠ 0. A zero at both evaluations is inconclusive."
  }
]
