[
  {
    "idea": "Test the first surviving three-row Schur coefficients for μ=(3h−1,2h−1) and (3h,2h−1), with k=−h and h=2,3.",
    "why": "In two variables, J_(a,b)=(x₁x₂)^b (t;q)_b (q^(a−b)t²;q)_b J_(a−b). Since b>h, (t;q)_b vanishes at t=q^(−h). Thus every Schur coefficient with at most two rows is zero; three rows are the first place a sign failure could appear.",
    "compute": "Write F=q^(h∑ᵢiμᵢ)J_μ(x;q,q^(−h))/(q−1)^|μ|. Compute F in three variables by (2.5), transferring one row of μ′ at a time. Each row has at most two cells and hence at most 24 signed nonattacking states; all descents and triples are local to adjacent rows. For each three-part λ, extract [x^(λ+(2,1,0))] (x₁−x₂)(x₁−x₃)(x₂−x₃)F.",
    "progress_signal": "A negative integer at degree d of this alternant coefficient certifies (μ,−h,λ,d). Three-variable extraction gives the actual Schur coefficient, and a different power of q only shifts d."
  },
  {
    "idea": "Test near-column Schur targets λ=(r,1^(n−r)), r=2,3,4, for μ=(5,4,4,3), (6,5,5,4), and (5,4,4,4,3), with k=−1,−2,−3.",
    "why": "The column coefficient has a product evaluation, but its neighboring hook coefficients involve cancellation between horizontal-strip contributions. These are hook targets, not hook inputs covered by Corollary 4.6.",
    "compute": "Use the plethystic identity [s_λ]J_μ=(−1)^(n−r)[z^(r−1)](J_μ[z−1]/(z−1)). Only the first r numerator coefficients are needed. Compute [z^j]J_μ[z−1] by one-variable Macdonald branching: sum (C_μ/C_ν)ψ_(μ/ν)J_ν[−1] over horizontal j-strips μ/ν, where C is the product in (1.1) and ψ is the P-basis branching weight. The evaluation in the proof of Theorem 6.1 gives J_ν[−1]=∏_{c∈ν}(t^(leg′(c)+1)−q^arm′(c)). Sum at generic t before specializing and normalizing, so removable poles do not produce false hits.",
    "progress_signal": "Record an exact negative normalized hook coefficient at a specified q-degree. Only strips of size at most three enter, even for the size-20 inputs."
  },
  {
    "idea": "Search arbitrarily large |k| at degrees where a new power of t first contributes, starting with μ=(4,3,1) and (3,3,2).",
    "why": "A small-|k| scan mixes contributions that separate when |k| grows. At the boundary of each separated degree range, the sign test becomes a polynomial in h=−k, so these ranges can be checked for infinitely many h without extrapolation.",
    "compute": "Compute H̃_μ by (2.3). For each λ form G=[s_λ]H̃_μ[(u−1)X;q,u]=∑b_ij q^i u^j using p_m↦(u^m−1)p_m. By (1.4), the normalized coefficient is G(q,q^h)/(q−1)^n. Set A=∑ᵢ binom(μᵢ,2), the inversion bound. Test d=hv+s for 1≤v≤deg_u G and 0≤s≤A. Its coefficient is (−1)^n∑_{D≥0} b_ij binom(D+n−1,n−1), where D=h(v−j)+s−i. For h>A the included pairs (i,j) are fixed because i≤A. Isolate the real roots of this polynomial in h and test an integer in each negative interval intersecting h>A.",
    "progress_signal": "An integer h in a negative interval gives an explicit k, degree, and exact coefficient. If none exists, that rules out every h>A in the tested degree ranges for these shapes, not just a finite sample."
  }
]
