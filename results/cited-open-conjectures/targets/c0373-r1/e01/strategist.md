[
  {
    "idea": "A shallow failure occurs on a shoulder of the LIS distribution: test 129 ≤ n ≤ 400, |k − 2√n| ≤ 4n^(1/6), and orders 2 through 4.",
    "why": "The peak broadens on the n^(1/6) scale, so adjacent products can nearly equal the central square. The limiting distribution does not determine the sign after repeated subtraction on the integer lattice.",
    "compute": "Batch the coefficients using Gessel's determinants in t=x². Start with F₀=1 and F₁=Σ tᵐ/(m!)²; the Toda identity gives Fⱼ₊₁=[Fⱼ(tFⱼ′)′−t(Fⱼ′)²]/Fⱼ₋₁. For N=400, K=56, start through degree N+K modulo primes p>N+K whose product exceeds N!. Reconstruct Pₙ,ⱼ=(n!)²[tⁿ](Fⱼ−Fⱼ₋₁) by CRT before applying L. Include four extra coefficients on each side and shrink the window at each step.",
    "progress_signal": "A certificate is (n,k,r) and the exact preceding triple (u,v,w) with v²−uw<0. A small positive difference is not a counterexample."
  },
  {
    "idea": "A modest row survives four iterations but develops an isolated curvature spike at orders 5 through 12. Test every index for 1 ≤ n ≤ 128.",
    "why": "For a positive iterate, put qₖ=aₖ₋₁aₖ₊₁/aₖ². After applying L, this ratio becomes qₖ²(1−qₖ₋₁)(1−qₖ₊₁)/(1−qₖ)². Thus a local peak in q can grow past 1 even when the previous iterate was positive everywhere.",
    "compute": "Generate complete rows with the same determinant recurrence at N=K=128, then iterate with integers and zero boundary values. Stop on a negative entry or when a nonnegative iterate satisfies aₖ²≥3aₖ₋₁aₖ₊₁ at every index: this inequality is preserved by L.",
    "progress_signal": "Record the first negative entry and its preceding triple. If a row reaches the factor-3 bound, it is ruled out at every future order, not merely through order 12."
  },
  {
    "idea": "A failure near the increasing-permutation endpoint occurs only over a finite interval of n. Test k=n−d for 1 ≤ d ≤ 10 and 1 ≤ r ≤ 4 symbolically.",
    "why": "At fixed deficit d, the coefficients are eventually polynomials in n. This makes it possible to detect a short interval of negative values that sampling widely spaced n could miss.",
    "compute": "For n≥2(d+r) and 0≤j≤d+r, RSK gives Aⱼ(n)=Pₙ,ₙ₋ⱼ=Σ_{μ partitioning j}(f^(n−j,μ))². The hook formula makes each tableau dimension a polynomial of degree j in n, so 2j+1 exact stable-range evaluations determine Aⱼ. Set Aⱼ=0 for j<0 and form Q(n)=(LʳA)𝒹 symbolically. Isolate its real roots exactly and test the negative intervals for integers in the stated range.",
    "progress_signal": "An integer n in a negative interval gives the explicit certificate (n,n−d,r,Q(n)). If no such integer exists, the entire stable-range family for that (d,r) is ruled out."
  }
]
