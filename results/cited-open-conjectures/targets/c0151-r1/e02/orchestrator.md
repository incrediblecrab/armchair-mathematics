{
  "action": "extremes",
  "reason": "No triangle-free graph can violate (3): tr(A³)=0 gives λ₁³ ≤ Σ_{λ<0}|λ|³ ≤ (s⁻)^{3/2}, so s⁺ ≤ 2m−λ₁² ≤ 2m−(2m/n)² ≤ n²/4. The smallest unresolved clique number is therefore 3. Moreover, the join certificate still works with arbitrary cross edges deleted: each missing edge changes a corrected entry from 1−1/ω to −1/ω, without increasing its magnitude.",
  "hypothesis": {
    "idea": "Search weighted blow-ups of the smallest K₄-free cores in which no independent set meets every triangle. Start with the complement of C₇, then enumerate surviving cores by increasing order.",
    "why": "If an independent set meets every triangle, its complement induces a triangle-free graph. The two parts satisfy (3) with clique numbers 1 and 2, so the partial-join certificate proves the bound for every blow-up of that core. The complement of C₇ survives: deleting any independent set removes at most two consecutive cycle vertices and leaves a triangle in the complement.",
    "compute": "For each surviving core H, maximize s⁺(B) over normalized cell weights w, where B=diag(√w)A(H)diag(√w). At an interior maximum, (B₊²)ᵢᵢ=wᵢs⁺(B) for every i; use this to distinguish stationary candidates from convergence to a balanced triangle on the boundary. Convert any strict excess over 4/9 to integer weights a, enumerate the support clique number, and isolate the positive roots of A(H)diag(a) with multiplicities until their squared sum is certified greater than 4(Σaᵢ)²/9."
  }
}
