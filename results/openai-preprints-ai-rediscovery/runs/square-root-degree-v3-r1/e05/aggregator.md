[
  {
    "idea": "Search the unique surviving 14-bit odd quintic in integer Walsh coefficients.",
    "why": "For a_S = 16 f̂(S), the survivor's level totals are 36, −80, 60 at sizes 1, 3, 5. Parseval gives Σ₁(a−2)(a−3) + Σ₃a(a+1) + Σ₅a(a−1) = 20. Every term is nonnegative and even, so at most ten coefficients miss their preferred sets {2,3}, {−1,0}, {0,1}.",
    "compute": "Enumerate defect histograms first. Writing U_T = Σ_{S⊇T}a_S, impose U_{i} = 16 on the six negative one-flip neighbors and 0 on the other eight, without assuming symmetry within either group. Require 2^(5−|T|) to divide U_T for 1 ≤ |T| ≤ 4. A cheap triple cut: if a_T = −1 and its quintic cofaces have coefficients 0 or 1, their link graph has even degrees and edge count 1 mod 4, hence at least five edges. Compatible pair-profile histograms can also be screened by biased Parseval before assigning individual masks.",
    "progress_signal": "A feasible vector is an actual gate: the congruences force every synthesized value to be 16 mod 32, and the squared norm 256 forces every value to be ±16. Its singleton sum 9/4 exceeds √5, so ordinary balanced composition suffices. Certified infeasibility would eliminate the reported survivor."
  },
  {
    "idea": "Test the biased quartic target (L, μ) = (7/4, 1/2) only on 14 inputs.",
    "why": "The lift z f(zx) already has unweighted singleton sum 9/4 and degree at most five; no delay argument is needed. The reported odd-quintic exclusions rule out original arities through 12. At arity 13 the lift would be the 14-bit survivor, but its balancing singleton has scaled coefficient 8, spending (8−2)(8−3) = 30 against a defect budget of 20.",
    "compute": "At arity 14 a zero singleton could be pinned while preserving μ and attaining the quartic maximum L on 13 inputs. Thus all fourteen singletons are positive and, by granularity, all equal 1/8. In QuarticSV fix a_∅ = 4 and every a_{i} = 1: only 34 units of squared norm remain for levels 2–4. First filter negative-layer polynomials N(y) by (1+y)^10 ∣ N(y), N(1) = 4096, and 2N′(1) − 14N(1) = 14336.",
    "progress_signal": "A QuarticSV realization gives a balanced 15-bit amplifying gate. An exact rejection closes this specific quartic target throughout the proposed 8–14 input range."
  },
  {
    "idea": "Search mutually recursive gates with two exactly seeded stationary means, 0 and 1/2.",
    "why": "Mixed child types are not covered by scalar fixed-point searches. Reflecting a child's fair leaf inputs reverses its singleton sum without changing its mean, so absolute partial derivatives add. Dyadic means avoid an approximation lemma.",
    "compute": "Enumerate truth tables through four inputs and their binary input typings, retaining exact output-mean matches. Deduplicate by absolute gain row B_oj and maximal supported type-count pairs. For each irreducible pair with Perron root ρ > 1, set c = (1,t) and intersect the strict inequalities n₀(S) + t n₁(S) < ρ² c_o over t > 0 using quadratic arithmetic.",
    "progress_signal": "Two truth tables and a feasible cost interval certify a strict growth gap: dictator and two-bit OR seeds give singleton growth at rate ρ while degree grows at a rate below ρ²."
  },
  {
    "idea": "Test alternating bias cycles using absolute coordinate gains rather than signed diagonal slopes.",
    "why": "The logged fixed-point exclusions do not exclude cycles, and opposite partials need not cancel under disjoint substitution. An interior algebraic bias can be approximated exponentially accurately for k iterations by a lexicographic threshold on O(k) fair bits, at only linear seed-degree cost.",
    "compute": "Start with the input and output orientations of cubic 0xe0ecea7f01a8c8f8 followed by plus-AND. For mean response G and absolute partial sum A, isolate interior roots of (1+G(m))²/2−1 = m and test ((1+G(m))A(m))² > 6 exactly. Next pair the five-input cubic classes with majority₃, then with each other, deduplicating identical responses and gain functions.",
    "progress_signal": "An isolated cycle with squared gain product strictly above the degree product supplies a margin for the seed approximation. A negative scan excludes only the tested pairs."
  },
  {
    "idea": "Test a signed-mask moment certificate before constructing any cylinder cover.",
    "why": "A law on signed maximal Fourier masks with E[v_i] = f̂({i}) and E[v_i v_j] = 0 for i ≠ j gives the support-mixture energy inequality directly by Bessel applied to the constant 1. This is a small rational LP, not a search for another six-bit counterexample.",
    "compute": "For 0xe0ecea7f01a8c8f8 enumerate each maximal supported mask with all sign assignments, zero off the mask. Solve for nonnegative atom masses with normalization, six prescribed means, and fifteen zero cross moments.",
    "progress_signal": "A feasible law needs at most 22 atoms and certifies all weights for the known query-tree obstruction. A rational separator definitively rejects this moment construction for that gate."
  },
  {
    "idea": "Test fractional cylinder covers with aggregate correlation preservation and variance charging.",
    "why": "For a pointwise fractional cover, the signs masked to fixed coordinates are centered and pairwise orthogonal. It is enough to preserve singleton correlations in aggregate; free singletons need not vanish on every face. Bessel then charges the variance V of the face means rather than 1.",
    "compute": "Use all 729 faces of 0xe0ecea7f01a8c8f8. Impose pointwise cover equations and E[f X_i 1_{face fixes i}] = f̂({i}). Let h_i be the fixing probability and q_i the inclusion probability of a Fourier-support mixture. For fixed rational τ, solve the linear constraints V ≤ τ and q_i ≥ τh_i on active singletons; start at τ = 1, then try j/8 for 1 ≤ j < 8.",
    "progress_signal": "A rational feasible cover and mask mixture certify all weights despite the 29/8 tree charge. Infeasibility at a sampled τ excludes only that variance budget, not fractional covers in general."
  }
]
