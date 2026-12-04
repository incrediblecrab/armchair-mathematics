[
  {
    "idea": "Prove P by compressing the biased output law to d coin flips. Let H(t) be the expectation of f on independent signs of mean t, and d its degree. Write H(t/2) uniquely as E[b_J] for J distributed as Binomial(d,(1−t)/2). Seek a universal bound |b_j| ≤ M for Boolean f.",
    "why": "Differentiating at zero gives singletonSum(f)/2 = E[b_J(d−2J)] under fair coins. Cauchy–Schwarz then proves P with C = 2M. The compression concerns only the output expectation; it need not compute f by querying d inputs.",
    "compute": "Start with M = 1. Convert H(t/2) to Bernstein coefficients exactly for the cyclic quintic, majority gates, and their depth-two and depth-three disjoint compositions. Polynomial composition avoids enumerating the large cubes. Use T₅(t/2) as a negative control: its j = 2 coefficient is 3/2, so boundedness of H alone cannot prove M = 1.",
    "progress_signal": "An exact Boolean coefficient above 1 refutes the proposed normalization, not P. A positive first theorem is a uniform coefficient bound for all iterates of one expanding gate, rather than a bound at finitely many depths."
  },
  {
    "idea": "Construct a counterexample by switching parity-labelled faces that can cross earlier switches, rather than packing disjoint patterns. On a face C fixing k coordinates, require f = aχ_T, where T contains r free coordinates. Negate f on C and its antipodal face together.",
    "why": "For odd f the change is odd and has degree at most k+r, so k+r ≤ 8 preserves degree at most seven. For r = 0 the singleton gain is −4a·2^(−k) times the sum of the fixed signs; for r = 1 it is −4a·2^(−k); for r ≥ 2 it is zero. Thus neutral moves can change which improving moves are legal without sacrificing score.",
    "compute": "Start on 16 bits with padded majority-seven. An explicit neutral first move fixes four voters positive and four unused bits negative, immediately introducing four new variables. From that table scan legal face pairs with k+r = 8, retaining distinct neutral neighbors as well as improvements. Store the switch lists and check resulting tables by an integer Walsh transform.",
    "progress_signal": "32·singletonSum ≥ 85 gives a replayable balanced gate strictly above √7, the seed needed for a disjoint-iteration proof of not-P. Short of that, report the best replayable score and the exact best one-switch gain from that table."
  },
  {
    "idea": "Test a fourth-moment sum-of-squares proof of P, starting where second moments provably fail. For Fourier unknowns c_S impose the Boolean identities Σ_{S△T=U} c_S c_T = 1[U=∅], not just Parseval.",
    "why": "There is an exact quadratic-relaxation obstruction on nine bits. Put u = (1,…,1)/3, D = diag(x), R = 2uuᵀ−I. The unit vector polynomial v = −DRDRDu is an odd cubic. Its Fourier-vector Gram matrix satisfies every Boolean convolution identity, yet ⟨u,v⟩ = 3t−4t³ for t = Σxᵢ/9, with singleton sum 143/81 > √3. Scalar commutativity at fourth order is therefore a concrete next test.",
    "compute": "Verify that rational Gram witness, then use the 93 odd cubic coefficients on nine bits. Multiply each convolution identity by all monomials of degree at most two, impose positivity of squares of quadratics, and reduce by coordinate permutations. Target the inequality 3−(Σᵢ c_{ {i} })² ≥ 0.",
    "progress_signal": "A rational PSD certificate identifies fourth-order identities to generalize in n; a rational feasible pseudomoment table with negative target rules out this proof order already for odd cubics. Neither outcome is mistaken for a Boolean counterexample."
  }
]
