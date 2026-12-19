{
  "action": "deepen",
  "reason": "Test growing leading deficits, not just the next cutoff. A candidate generating function removes the need to enumerate partitions and makes exact searches feasible where the near-diagonal margin is small.",
  "hypothesis": {
    "idea": "Let G_a(v)=P_{v,v-a} and H_v(t)=Σ_{h=0}^v binom(v,h)^2 h! t^h. For v≥2a, conjecturally G_a(v)=[z^a](1-z)^{2v-1}H_v(z/(1-z)^2). Thus when m−1≥2r, the full difference at degree m+n−r can be computed without enumerating any shapes.",
    "why": "In this range every partition μ of a gives an admissible shape (v−a,μ). Expanding its first row gives f^(v−a,μ)=Σ_i (−1)^i binom(v,a−i) f^(μ/(1^i)). After squaring and summing over μ, the Young-lattice identity DU−UD=I should evaluate the skew-tableau inner products and yield the proposed formula.",
    "compute": "Derive the identity and cross-check it against hook lengths at v=2a and against the existing census. Then compute [z^r](1−z)^{2(m+n)−2}(H_{m−1}(t)H_{n+1}(t)−H_m(t)H_n(t)), with t=z/(1−z)^2, for 17≤r≤128, max(201,2r+1)≤m≤2000, and n=m,m+1. Include m=2r+1 whenever it lies beyond the census so the deficit grows linearly with size. Independently recompute any negative full coefficient by RSK or Gessel before reporting it."
  }
}
