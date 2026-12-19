[
  {
    "idea": "Test whether rectangle complementation exposes a negative coefficient for λ=(a,a−1,a−1), μ=(a−2,a−2,a−2,2,2), with a=6,7,8 and k=2,4,8.",
    "why": "In five variables these are the complements of ρ=(a,a,1,1) and τ=(a−2,a−2,2,2,2) in the a-by-5 rectangle. Complementation preserves the monic transition coefficient, but changes the integral hook factor. For even k the change divides out two factors vanishing at t=−1, while none of its numerator factors vanishes there. Thus positivity of the smaller entry does not certify the larger one.",
    "compute": "Compute Cρτ(k) by memoized Macdonald branching and triangular Hall–Littlewood conversion. The complement identity gives Cλμ(k)=Cρτ(k)·∏_{j=1}^{a−2}[kj+3]/([k(a−1)+4][2]). Perform exact polynomial division before inspecting signs. Start with a=6, where the smaller entry has degree |ρ|=14 and is covered by the paper's checks.",
    "progress_signal": "Record the least negative degree d of the quotient, if any, and independently reproduce its integer coefficient from [z^μ]Δ_t(z)Fλ(z) in five variables. A nonzero division remainder indicates a computation error, not a counterexample."
  },
  {
    "idea": "Search a fixed distance below the leading term for λ=(2r+1,r+1,r−2), μ=(r+1,r,r,r−1), r=4,5,6. One Hall–Littlewood calculation per pair tests this upper edge for arbitrarily large k.",
    "why": "Put D=k n(λ′)+n(μ), Δ=n(μ)−n(λ)=3r, and Bλ(t)=∏ᵢ(t;t)_{mᵢ(λ)}. For 0≤j<k, [t^(D−j)]Cλμ(k) equals [t^j]U, where U=t^Δ Bλ(t)bλμ(1/t,t)/(1−t)^|λ|. Indeed Fλ agrees modulo t^k with Bλ(t)Pλ(t)/(1−t)^|λ|; simultaneous inversion gives the upper edge, and t^Δ clears the negative powers of every contributing Kνμ(1/t). This tests cancellation below the known monic term, not the lowest q-term.",
    "compute": "Compute bλμ(1/t,t) by the four-variable constant term (4.3). Write U=R/(1−t)^|λ| with polynomial R. Check j<deg R directly; for j≥deg R the coefficient is the polynomial Σᵢ Rᵢ binom(j−i+|λ|−1,|λ|−1). Isolate its real roots and test the integer sign intervals.",
    "progress_signal": "A negative value at j specifies k=j+1 and d=D−j; verify that coefficient by direct Macdonald branching and Hall–Littlewood conversion. Otherwise the calculation excludes every offset j<k for that pair, not just the sampled values of k."
  },
  {
    "idea": "Test small-k interior coefficients for λ=(2m+1,2m,m+1,m,1), μ=(2m−1,2m−1,m+2,m−1,2,2), with m=3,4 and k=2,3.",
    "why": "The five successive prefix deficits are (2,3,2,3,2). Transfers across every cut can contribute to the same coefficient, with no equal-prefix split and no common six-row column to remove. Yet the deficits stay fixed from degree 21 to degree 27, so the interacting transfers can be computed without constructing either full degree block.",
    "compute": "Set zᵢ=xᵢ₊₁/xᵢ and δ=(2,3,2,3,2). Compute x^(−λ)Pλ(x;t^k,t) from the six-variable Macdonald difference eigenrelation, retaining only z^β with 0≤β≤δ componentwise: just 432 slots. Use symmetry for nonpartition weights and the eigenrelation for dominant weights. Multiply by the normalized λ-hook product and Δ_t(x); [z^δ] is the entire Cλμ(k), since all discarded root exponents can only increase.",
    "progress_signal": "Inspect every degree of each of the four normalized polynomials. For any negative integer, report (λ,μ,k,d) and reproduce it by branching followed by unitriangular subtraction using the Hall–Littlewood tableau weights (2.21)–(2.23)."
  }
]
