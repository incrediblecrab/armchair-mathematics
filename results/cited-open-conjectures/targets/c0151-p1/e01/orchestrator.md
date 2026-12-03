{
  "action": "swarm",
  "reason": "The triangle-free case is provable: tr(A³)=0 implies (s⁻)^(3/2) ≥ Σ_{λ<0}|λ|³ = Σ_{λ>0}λ³ ≥ λ₁³, where s⁻ is the negative square sum. Thus s⁺ ≤ 2m − (2m/n)² ≤ n²/4. Also, when χ=ω, the Ando–Lin bound s⁺ ≤ 2m(1−1/χ) and Turán’s theorem give (3). A counterexample therefore needs ω≥3, χ>ω, and 2m>n²(1−1/ω)².",
  "hypothesis": {
    "idea": "Search nonuniform independent-set blow-ups of dense imperfect cores, starting with odd wheels, complements of odd cycles, and joins of odd cycles with cliques.",
    "why": "Blow-ups preserve the core’s clique number while changing its positive eigenvalues. Unequal part sizes can approach a tight balanced Turán graph in ways uniform blow-ups cannot.",
    "compute": "For core adjacency matrix B and positive integer part sizes aᵢ, set n=Σaᵢ and Qᵢⱼ=Bᵢⱼaⱼ. The blow-up has the spectrum of Q plus zeros. Enumerate core cliques exactly, discard sizes failing the density threshold, and test s⁺(Q)>n²(1−1/ω)². Certify any positive margin using the characteristic polynomial and rational isolating intervals with multiplicities."
  }
}
