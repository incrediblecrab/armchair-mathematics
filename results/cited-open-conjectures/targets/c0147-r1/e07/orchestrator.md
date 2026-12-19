{
  "action": "deepen",
  "reason": "Every negative cubic summand tested left a specialized coefficient of at least 866. Rather than add a fourth layer, test all degrees for nearly rectangular three-row sources. These can lie far below the branching upper bound, yet their coefficients can be extracted without inverting a long dominance interval.",
  "hypothesis": {
    "idea": "Test μ=(m+2,m+1,m) for 3≤m≤8 and k=2,3, against every λ≤μ of length at most 3k. Look for a negative coefficient after specialization and normalization, not merely a negative summand.",
    "why": "In three variables Y=(y₁,y₂,y₃), Pμ(Y)=(y₁y₂y₃)^m Pν(Y) with ν=(2,1). Thus one degree-three Macdonald polynomial suffices for the whole family. Finite-variable Macdonald orthogonality extracts the desired coefficient directly, even deep in the dominance interval.",
    "compute": "Compute Pν from (2.1) at t=q^k. Set F=sλ(yᵢqʲ : 1≤i≤3, 0≤j<k), Δ=∏_{i≠h}∏_{j=0}^{k−1}(1−qʲyᵢ/yₕ), and CT=constant term in Y. By the Macdonald Cauchy identity, the normalized Schur coefficient is ∏_{c∈μ}[arm(c)+1+k·leg(c)] times CT(F·Pμ(Y⁻¹)·Δ)/CT(Pν(Y)·Pν(Y⁻¹)·Δ), where [u]=(1−qᵘ)/(1−q). Perform the division exactly and scan through the reciprocal midpoint. For any negative entry, independently recompute [qᵈsλ] from (2.1) and (1.1) before reporting μ, λ, k, d and its value."
  }
}
