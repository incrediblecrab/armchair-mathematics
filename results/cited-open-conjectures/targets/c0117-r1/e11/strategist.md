[
  {
    "idea": "Test the diagonal where the first row starts constraining the typical shape beneath it: m=n=s=h²+2h+a, d=4h+b, for 16≤h≤21, |a|≤h and |b|≤10.",
    "why": "Removing a first row of length k leaves a partition of s−k whose first row must be at most k. At k=2h and s=h²+2h, this cap equals 2√(s−k), the leading Plancherel edge for the remainder. Both factors encounter that transition at the same width. This targets a moving shape constraint, not a negative fixed-width minor.",
    "compute": "Compute all widths through K=max(d)−1, not just those near 2h. A fast exact route for the Gessel series is T₀=1, T₁=Σ zʲ/(j!)², Tₖ₊₁Tₖ₋₁=Tₖ(Tₖ′+zTₖ″)−z(Tₖ′)². For rows through N=max(s)+1, start through degree N+K, use primes greater than N+K, and reconstruct (j!)²[zʲ]Tₖ by CRT with modulus product greater than N!. Difference adjacent widths and convolve.",
    "progress_signal": "Let Z(a,b,d)=[xᵈ](P_aP_b)/(a!b!). Track the largest exact ratio s·Z(s,s,d)/((s+1)·Z(s−1,s+1,d)). Crossing 1 gives a negative D; a peak that stays below 1 across the transition is evidence against this mechanism."
  },
  {
    "idea": "Search the asymmetric band where the long factor is exactly stable but the short factor has exhausted its entire degree range. Take m in {96,128,160,192}, m≤t≤⌊5m/4⌋, max(257,2t−1)≤n≤2m+t−5, and d=m+n−t.",
    "why": "Here the stable formula is exact for every contributing coefficient of the long factor. On the short side it can assign weight even to deficits greater than the permutation length. The question is whether the aggregate short-side correction reverses the stable prediction, rather than whether the first Catalan boundary correction does.",
    "compute": "Compute the two exact reversed short rows R by Gessel's formula. Using F from the log, evaluate D=[yᵗ](R_{m−1}F_{n+1}−R_mF_n). Tabulate all long rows cheaply modulo y^(max(t)+1) by F_{j+1}=(1+(2j−1)y+y²)F_j−j²y²F_{j−1}, initialized from the displayed formula for F₀,F₁.",
    "progress_signal": "Compare the signed correction C=[yᵗ]((F_{m−1}−R_{m−1})F_{n+1}−(F_m−R_m)F_n) with the full stable gain G=[yᵗ](F_{m−1}F_{n+1}−F_mF_n). The exact threshold is C>G, and the certificate is D=G−C, not the sign of either correction term."
  },
  {
    "idea": "Test an even-cut resonance away from the diagonal: even m from 258 to 272, n=m+2 or m+4, and ⌊2m/3⌋≤d≤⌊4m/3⌋.",
    "why": "The coefficient [xᵈ]P_mP_n counts permutations of m+n with LIS d and a direct-sum cut at m: the first m positions contain exactly [m], and LIS lengths add across the cut. Permutations whose indecomposable blocks all have even length can contribute at m but never at m−1. A failure is possible if the other permutations do not compensate for this exact arithmetic deficit.",
    "compute": "Compute full D by the row recurrence above and compare its relative margin D/[xᵈ](P_mP_n) at neighboring cuts with the same total length. To diagnose the deepest dips, form P(z,x)=ΣP_j(x)zʲ, I=1−1/P, and E=1/(1−I_even), retaining only even powers of z in I_even. By unique direct-sum decomposition, A=[xᵈ]([zᵐ]E)([zⁿ]E) is the exact all-even deficit.",
    "progress_signal": "Look for a dip at the even cut absent at both odd neighbors. The complementary sector contributes D+A, so only D+A<A, with the full integer D reported, refutes the conjecture. Without such a crossing, the existing evidence still favors it."
  }
]
