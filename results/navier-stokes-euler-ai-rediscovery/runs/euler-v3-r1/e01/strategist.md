[
  {
    "idea": "Bridge `AdmissibleInit` to Sobolev estimates: prove that every spatial derivative of an admissible datum is in L².",
    "why": "This supplies the initial-data estimates for a Sobolev continuation approach and rules out a counterexample based on infinite energy at time zero.",
    "compute": "Fix `m` and take `K = 2` in `rapid_decay`. The squared derivative norm is bounded by `C² / (1 + ‖x‖)^4`, which is integrable in dimension three. Use `cinf` for measurability and specialize to `m = 0` for the velocity.",
    "progress_signal": "A Lean lemma proving `∀ m : ℕ, MemLp (fun x => ‖iteratedFDeriv ℝ m u₀ x‖) 2` from `AdmissibleInit u₀`, with `MemLp (fun x => ‖u₀ x‖) 2` as its zero-order corollary."
  },
  {
    "idea": "Test an exact self-similar blowup construction against both energy and helicity before searching for a profile.",
    "why": "For a nonzero rapidly decaying profile, constant energy fixes the similarity exponents. Nonzero constant helicity requires incompatible exponents, so this test can exclude a class of candidate counterexamples without solving the profile equation.",
    "compute": "Set `s = T - t > 0` and `v(x,t) = s^(-a) U(x / s^b)` with Euler scaling `a + b = 1`. Prove by dilation that energy scales as `s^(3*b - 2*a)` and helicity `∫ v · curl v` as `s^(2*b - 2*a)`. Keep conservation as an explicit hypothesis, not an inference from `bounded_energy`.",
    "progress_signal": "A Lean lemma showing that constancy of nonzero energy forces `(a,b) = (3/5,2/5)`, at which exponents helicity scales as `s^(-2/5)`. Thus any such profile with conserved helicity must have zero helicity."
  },
  {
    "idea": "Reduce the positive direction to gluing compatible finite-time solutions with one common energy bound.",
    "why": "This separates the analytic continuation problem from the formal passage to infinite time. Mere existence on every finite interval does not supply compatibility of the chosen solutions or a uniform energy bound.",
    "compute": "Use the relatively open horizons `Iₙ = [0,n+1)`. Require velocity and pressure to agree on overlaps. Define the global pair pointwise using any covering horizon, then prove it agrees locally within `[0,∞)` with a single patch. Transfer `ContDiffOn` and `derivWithin` by that local equality, including at `t = 0`.",
    "progress_signal": "For fixed `u₀`, a Lean equivalence between `∃ v p, EulerGlobalSol u₀ v p` and existence of a compatible family on the `Iₙ` with one strict energy bound. Restriction proves the reverse construction needs no uniqueness or pressure normalization assumption."
  }
]
