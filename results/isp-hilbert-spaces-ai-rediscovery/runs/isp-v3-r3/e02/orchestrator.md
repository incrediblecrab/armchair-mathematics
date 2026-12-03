{
  "action": "extremes",
  "reason": "The orbit-span criterion leaves every operator in play. A spectral shift can reduce the unresolved case to operators with dense, nonclosed range without changing a single invariant subspace.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove in Lean that P is equivalent to its restriction to injective operators with dense, nonsurjective range.",
    "why": "Choose λ in the complex spectrum of T and set S = T − λI. The invariant subspaces of S and T coincide. If S = 0, any line works. Otherwise, a nonzero kernel or a nondense range gives a nontrivial closed invariant subspace via ker S or the closure of range S. In the remaining case S is injective with dense range, but cannot be surjective: the bounded inverse theorem would contradict λ being spectral.",
    "compute": "Formalize the shift equivalence and the kernel/range witnesses first, then combine spectrum nonemptiness with the bounded inverse theorem to prove the restricted equivalence. This isolates the continuous-spectrum case; it does not decide it."
  }
}
