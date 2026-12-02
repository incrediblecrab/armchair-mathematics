[
  {
    "idea": "Look for a fifth- or higher-order failure in the Tracy–Widom window, where k is within a few n^(1/6) of 2√n.",
    "why": "On a smooth profile sampled at spacing h, L has leading term h²((f')²−ff''). Each iteration therefore tests new derivative information: a smooth, log-concave peak need not remain log-concave after four transforms.",
    "compute": "Start with n=64,96,128,160,192,224,256. Test depths 1–12 at every k with −5≤(k−2√n)/n^(1/6)≤2, retaining a radius-12 input halo. Generate exact rows using the Toda recurrence for Gessel's series: D₀=1, D₁=Σs^j/(j!)², Dᵣ₊₁Dᵣ₋₁=Dᵣ(sDᵣ')'−s(Dᵣ')². Then Pₙ,ₖ=(n!)²[sⁿ](Dₖ−Dₖ₋₁). Degree 512 initially suffices for the whole table through n=256; use primes above 512 and reconstruct the counts once their product exceeds 256!.",
    "progress_signal": "For consecutive entries (a,b,c) of each positive iterate, rank sites by the exact margin (b²−ac)/b² and fill in neighboring n around the smallest margins. A negative margin gives a certificate: report n, k, depth, the radius-depth input counts, and the exact negative integer b²−ac."
  },
  {
    "idea": "Target the broad right shoulder near k=(2−√2)n, not the mode, for a delayed loss of log-concavity.",
    "why": "Counting permutations with a marked increasing k-subsequence gives Mₖ=(n!)²/((k!)²(n−k)!). Its log-curvature log(Mₖ²/(Mₖ₋₁Mₖ₊₁)) is approximately 2/k+1/(n−k), minimized at (2−√2)n. This suggests a specific place to look for weak curvature; M is a locator, not a substitute for P.",
    "compute": "Use the exact P table for every 64≤n≤256. Search within n/16 of the predicted k through depth 16, with a radius-16 halo. To avoid huge integers during screening, track qᵢ=aᵢ₋₁aᵢ₊₁/aᵢ² on positive iterates. Its exact update is q'ᵢ=qᵢ²(1−qᵢ₋₁)(1−qᵢ₊₁)/(1−qᵢ)². Use outward-rounded dyadic bounds; recompute any possible crossing of 1 or zero denominator directly by integer L on the original stencil.",
    "progress_signal": "A verified qᵢ>1 gives a negative entry at the next depth; qᵢ=1 alone does not. Conversely, if a whole positive row reaches qᵢ≤1/3 everywhere after nonnegative steps, it is settled for all remaining depths: the update gives q'ᵢ≤1/4. A shoulder window alone cannot certify the whole row."
  },
  {
    "idea": "At fixed right-end defect d=n−k, test whether finite-n corrections create a sign reversal that the leading tail asymptotic misses.",
    "why": "Unlike the proportional shoulder, each fixed defect gives an exact polynomial in n. This permits testing arbitrarily large n rather than extrapolating from a finite table.",
    "compute": "Take 2≤d≤8 and 2≤t≤5. For each 0≤j≤d+t, interpolate Pₙ,ₙ₋ⱼ from 2j+1 integer samples with n≥max(1,2j). Compute each sample by summing squared hook-length dimensions of shapes (n−j,μ) over μ partitioning j. Each dimension is polynomial of degree j on this range, so interpolation is exact. Set negative defects to zero and apply L in the defect index. The resulting F(n)=(LᵗPₙ)ₙ₋d has degree at most 2^(t+1)d and is valid for n≥2(d+t).",
    "progress_signal": "Check F(n) at every integer from 2(d+t) through 2048. Then compute all forward differences at 2048 through the degree bound. If they are nonnegative, Newton's binomial expansion rules out every larger n for that (d,t). Mixed differences are not a counterexample: require an explicit integer n with exact F(n)<0."
  }
]
