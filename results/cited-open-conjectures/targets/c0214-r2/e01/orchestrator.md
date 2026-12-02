{
  "action": "team",
  "reason": "It suffices to search for a negative linear coefficient. For the inclusion matrix Z of strict partitions in a fixed staircase, (Z^t)_{μ,λ} counts exactly the requested fillings: the intermediate partitions record the cells below each entry threshold. Thus [t^k](Z^t)=(log Z)^k/k!. If log Z is entrywise nonnegative, every coefficient for every shape in that staircase is nonnegative.",
  "hypothesis": {
    "idea": "Search for a connected skew shifted interval with (log Z)_{μ,λ}<0. Use three parallel searches: exhaustive small staircases, larger ordinary skew ribbons with varied run lengths, and larger shifted shapes meeting the diagonal with asymmetric branches.",
    "why": "The linear-coefficient reduction loses no counterexamples: a negative higher coefficient forces a negative linear coefficient on some subinterval. Disconnected shapes can be skipped because their filling polynomials factor and each nonempty component has zero constant term.",
    "compute": "For d=|λ|-|μ|, let c_k count strict chains μ=ν₀⊊⋯⊊ν_k=λ, computed by dynamic programming on intermediate strict partitions. With L=lcm(1,…,d), test the integer S=Σ_{k=1}^d (−1)^{k−1}(L/k)c_k. A hit gives the exact certificate [t]|ShPP_{λ/μ}(t−1)|=S/L<0; retain λ, μ and the chain counts for independent verification."
  }
}
