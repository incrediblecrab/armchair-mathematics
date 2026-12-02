[
  {
    "idea": "Exhaust the adjoint quotient of finite E8: take J = S minus {s7} in the paper’s numbering, and vary both x and w over all 240 maximal representatives.",
    "why": "Table 1 gives a calibration pair at w = s7 w₀: x = w₀(J) has degree 119, but its eligible neighbor s7 x has degree 120. Other tops can be tested exhaustively without enumerating E8: W_J is the stabilizer of the highest root θ, whose orbit has just 240 elements.",
    "compute": "For each root ρ, find a shortest word pρ taking θ to ρ by BFS and set mρ = pρ w₀(J). For each top w, compute the root ideal P = {ρ : mρ ≤ w} by projected reduced subwords. Then d_w(mρ) is exactly the number of the 120 reflections t with tρ in P. For every zero-defect start, test all such t: the endpoint is eligible precisely when t mρ = m(tρ) and its length increases.",
    "progress_signal": "First recover degrees 119 and 120. Then, among pairs with a positive-defect mσ above x, minimize the number of defective eligible neighbors. Zero gives a certificate: output x, mσ, w and the complete eligible-neighbor degree list. A negative run settles this entire quotient."
  },
  {
    "idea": "In affine A3, take J = {s1,s3} and target a defective upward reflection that simultaneously destroys both right descents.",
    "why": "Maximal windows are decreasing in each of the position pairs (1,2) and (3,4). If u = x r for a cross-pair affine transposition r and both pairs become increasing, the maximal lift of u is z = u s1 s3. But x⁻¹z reduces modulo 4 to a four-cycle, so z cannot be a reflection neighbor. This gives a specific way to hide a defective coset outside the Grassmannian case of Corollary 1.6.",
    "compute": "Enumerate full-support maximal tops of length at most 14 using affine windows. Build each lower interval by subwords and its entire reflection graph by deleting each letter of one reduced word at every vertex, retaining nonreduced deletion products. Scan zero-defect maximal starts x for upward endpoints u of positive defect with both descents lost. For each match, inspect every upward neighbor of x that retains both descents, regardless of length jump.",
    "progress_signal": "A match already supplies an interior witness: x < u ≤ z ≤ w and q_w(z) = q_w(u) > 0. Record the windows and degrees of every eligible neighbor; the pair succeeds only if all those degrees equal ℓ(w)."
  },
  {
    "idea": "Test spherical tops in affine C3 at nonzero double-coset maxima. Use dominant integer triples λ = (a,b,c) with 5 ≥ a ≥ b ≥ c ≥ 0, finite Weyl group W_f, and wλ = t₋λ w₀(W_f).",
    "why": "Distinct double-coset maxima wμ and wν differ by a translation, never a reflection. Thus a degree rise from wμ to wν supplies an interior witness that cannot itself be an eligible neighbor. The remaining question is whether another orientation of a defective lattice point is visible from wμ.",
    "compute": "Obtain Pλ = {v(0) : v ≤ wλ} exactly by skipping or applying letters of a reduced word from right to left. At η in Pλ count the other points on the nine lines through η in directions eᵢ and eᵢ ± eⱼ; call the count R(η). The full degree is 9 + R(η): nine reflections fix η, and each counted point determines one affine reflection. Compare R with L = ℓ(wλ) − 9 = 6a + 4b + 2c.",
    "progress_signal": "Find 0 < μ < ν ≤ λ in dominance order with R(−μ) = L < R(−ν), and verify wμ ≤ wν ≤ wλ by subwords. For each counted point on a line through −μ, apply its unique reflection to wμ and test length increase and all three finite right descents. A certificate requires degree 9 + L at every endpoint passing both tests."
  }
]
