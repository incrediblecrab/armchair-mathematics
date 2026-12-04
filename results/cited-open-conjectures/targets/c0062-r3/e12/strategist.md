[
  {
    "idea": "Test complements whose hook normalization introduces a genuine division. Take σ=(w,w,1^{r−3}) in a w-by-r rectangle for (w,r)=(6,5),(5,7),(4,9). These size-14 seeds give complement sources of sizes 16, 21 and 22.",
    "why": "Complementation preserves the monic coordinate, not the normalized one. For (6,5), the multiplier is [k+3][2k+3][3k+3][4k+3]/([5k+4][2]). At even k both denominator factors vanish at t=−1 and none of the numerator factors do. Positivity of the seed therefore does not settle positivity of the quotient.",
    "compute": "For each size-14 target ρ of length r with ρ₁<w, form its rotated complement ρᶜ. Using the size-14 data, compute C_k(σᶜ,ρᶜ)=H_{σᶜ}C_k(σ,ρ)/H_σ by exact polynomial division for even k from 2 through 24. A concrete first pair is (6,5,5)→(4,4,3,3,2), from ρ=(4,3,3,2,2).",
    "progress_signal": "Record the first negative coefficient of the exact quotient and verify it by branching at that k. If none occurs, the scan excludes those complement pairs at the tested k without building any full transition matrix above size 14."
  },
  {
    "idea": "Test long first columns when k crosses the column height: λ=(5,4,2,1^{h−3}) and μ=(3,3,3,2,1^{h−3}), for h=12,18,24 and k=h−1,h,h+1.",
    "why": "The number of boxes outside the first column stays fixed, while the multiplicity of ones grows. Thus height-dependent Hall–Littlewood Pieri factors and arm-dependent Macdonald factors enter at comparable degrees when k is near h. The target has four nonsingleton parts and no equal-prefix cut.",
    "compute": "Expand each elementary product e_{ρ′} by vertical Pieri in both monic bases, starting with its tallest column. If B_M and B_H are the resulting matrices, extract H_λ(B_M⁻¹B_H)_{λμ}. Only ρ≤λ are needed: every such ρ has at most eight boxes outside its first column, so the unitriangular solve has at most 67 rows regardless of h.",
    "progress_signal": "Scan every coefficient through U=17k+h(h+1)/2+9. This gives either an explicit (h,k,d,A(k,d)<0) or nine complete exclusions across the proposed height threshold; a sign in a Pieri subtraction alone does not count."
  },
  {
    "idea": "Look for a negative large-k interior slope, rather than a negative individual q-layer. Test λ=(m+3,m+1,m), μ=(m+1,m,m−1,4) for m=5,6,7.",
    "why": "The three proper prefix gaps are 2,3,4, so the dominance interval has at most 60 elements. This makes it inexpensive to ask whether a complete coefficient is eventually negative along d=xk, even if the first offending k is far beyond a direct scan.",
    "compute": "Compute F by four-variable branching and Hall–Littlewood inversion on the interval. With h_aj=[q^a u^j]F(q,1−u), take x=i+1/3,i+1/2,i+2/3 for 0≤i<Q. Form the polynomial R_x(k)=Σ_{a≤i,j<n} h_aj binom((x−a)k+n−j−1,n−j−1). For k divisible by the denominator of x and (x−i)k>max(0,deg_t F−n), this is exactly A(k,xk), since every j≥n term has vanished.",
    "progress_signal": "A negative leading coefficient of R_x guarantees a finite witness: double admissible k until R_x(k)<0 and report the exact integer, degree and pair. Nonnegative leading coefficients are evidence only about those rays, not a finite-k positivity certificate."
  }
]
