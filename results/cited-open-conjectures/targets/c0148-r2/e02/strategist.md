[
  {
    "idea": "Test whether a negative coefficient persists along an interior degree ray d = vh + θh in one of the two size-eight inputs, μ = (4,3,1) or (3,3,2).",
    "why": "The certified degrees stay within a fixed distance of vh. They do not determine the sign halfway between vh and (v+1)h, even as h grows arbitrarily large.",
    "compute": "Write the logged Schur numerator as Σ N_ab q^a u^b, with u = q^h and a ≤ A. In the gap A < s < h, the exact coefficient at d = vh+s is P(h,s) = Σ_{a,b≤v} N_ab binom((v−b)h+s−a+7,7), where the restriction b≤v applies only to b. For each λ and v, including v=0, expand P(h,θh) in h. Use rational root isolation to find negative intervals of its highest nonzero coefficient as a polynomial in θ on (0,1). Also test θ = 1/3, 1/2, 2/3 using the full polynomial to catch finite-h exceptions.",
    "progress_signal": "A negative interval supplies a rational θ=r/m and guarantees eventual negativity at h=mj. Report an explicit j with A<rj<mj and the exact negative binomial sum; a negative polynomial-basis coefficient alone is not a witness."
  },
  {
    "idea": "Test four-row Schur targets immediately below a simultaneous resonance: μ=(2h+3,h+2,1), h=2,3, starting with λ=(2h+1,h+2,2,1).",
    "why": "Both adjacent gaps among the first three parts are h+1. Moving one box across either gap swaps two exponents μ_i−h(4−i), preserving the specialized Macdonald eigenvalue. Meanwhile (1.1) has a vanishing factor at each gap. The leading Schur coefficient therefore vanishes, but that does not determine the sign of the nearby coefficients after cancellation.",
    "compute": "In four variables, scan four-part λ dominated by μ whose first three prefix sums differ from μ's by at most four. Use the triangular Macdonald operator D = Σ_i (∏_{j≠i}(t x_i−x_j)/(x_i−x_j)) T_{q,x_i}, with T_{q,x_i} replacing x_i by qx_i. Solve DJ = (Σ_i q^{μ_i}t^{4−i})J on the dominance interval [λ,μ], initializing [m_μ]J by (1.1). Each interval has at most 125 prefix-sum states. Extract [x^{λ+(3,2,1,0)}]ΔJ with Δ=∏_{i<j}(x_i−x_j), cancel at generic t, then specialize and normalize.",
    "progress_signal": "Record the first negative [q^d s_λ]F and verify that single coefficient by (2.5). A zero eigenvalue difference or an uncancelled pole is not evidence against positivity."
  },
  {
    "idea": "Test nearly rectangular two-column targets λ=(2^a,1^(18−2a)), a=7,8,9, for the three-column inputs μ=(3^4,2^2,1^2) and (3^5,2,1), at h=1,2,3.",
    "why": "The two-column theorem restricts the input, not the target. For these nonhook targets the desired coefficient is a difference of adjacent weight multiplicities near the center, where neither multiplicity alone determines the sign.",
    "compute": "By (1.4) and Schur transposition, B(z)=(ωF)(1,z)=H̃_μ[(1−q^h)(1+z);q,q^h]/(1−q)^18. Compute its numerator by standardizing (2.3) on four letters of weights 1,z,−q^h,−q^h z, reversing the reading-order tie rule for the two barred letters. Transfer one row at a time: triples and descents use only adjacent rows, and width three gives at most 64 row states. Divide exactly. The two-variable Schur formula gives [s_λ]F=[z^a](1−z)B(z).",
    "progress_signal": "At any degree d, [q^d z^a]B < [q^d z^(a−1)]B is an exact counterexample. Retain the two integers and their difference as the certificate."
  }
]
