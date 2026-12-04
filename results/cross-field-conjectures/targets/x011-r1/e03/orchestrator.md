{
  "action": "deepen",
  "reason": "Test the first unresolved size, n=8, with a bound that eliminates the transverse Gram matrix and replaces the eight axial coordinates by one scalar. If it succeeds, deletion also settles n=9. If it fails, the location and size of the gap identify where the relaxation needs sharpening.",
  "hypothesis": {
    "idea": "A smoothed absolute-value bound, optimized over its smoothing scale, may cap the relaxed eight-setting score at 35/16 for every ellipsoid parameter.",
    "why": "Write t²=(1−q)/q, let a_j∈[0,1] be the sign-aligned axial coordinates, and set ℓ=Σa_j=k+r with k=⌊ℓ⌋. For τ>0 define f_τ(z)=|z|+(τ−|z|)_+²/(2τ). Then √(z²+v²)≤f_τ(z)+v²/(2τ). The expected squared transverse norm before scaling is at most n−Σa_j²≤n−ℓ²/n. Moreover, E f_τ(Σs_j a_j) is symmetric and convex in a, so at fixed ℓ it is maximized by k ones, one fractional entry r if nonzero, and zeros. These facts give an upper bound independent of transverse dimension.",
    "compute": "Let R_k be a sum of k independent uniform signs and ε another independent sign. For n=8, test whether inf_{τ>0}[E f_τ(R_k+rε)+t²(8−ℓ²/8)/(2τ)] ≤ (35/16)√(1+t²) throughout the unresolved range 1225/2048<q<1 and 0≤ℓ≤8. Use exact binomial weights: between consecutive breakpoints |R_k+rε| the numerator has form A+Bτ+C/τ, so its minimum is explicit. Certify the resulting two-variable inequality by rational intervals or polynomial sign checks. If it fails, report an exact parameter pair witnessing failure of this bound only, not a RAC counterexample."
  }
}
