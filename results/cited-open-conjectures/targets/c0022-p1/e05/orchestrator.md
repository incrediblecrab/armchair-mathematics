{
  "action": "deepen",
  "reason": "Search from the folded graph rather than the cover. A realized diameter-5 graph can expose candidate covers at diameters 10 and 11 even if those covers appear in no catalogue. The fold also gives a small matrix for testing the scores before attempting a construction.",
  "hypothesis": {
    "idea": "A nonbipartite antipodal cover of a known diameter-m graph may have an interior winner. Start with m=4,5,6 and test both lift diameters 2m and 2m+1, skipping regimes already excluded.",
    "why": "Write barred parameters for the fold. At even diameter, u_m=0 and r divides the folded last backward count c̄_m. At odd diameter, put t=c_{m+1}; shell balance gives b_m=(r−1)t≤ā_m. Since u_{m+1}=−u_m/(r−1), the last diagonal entry in the recurrence for the near-half cosines is ā_m−rt. Thus each base array gives a finite search over cover parameters, without assuming bipartiteness.",
    "compute": "Enumerate these lifts from realized base arrays. Isolate the largest root of the near-half recurrence block, verify it is θ₁ in the full shell spectrum, and compare each eligible interior score with both endpoints by exact signs. For strict reversals, check full multiplicities before seeking a realization. For r=2, search binary edge voltages modulo vertex switching, imposing zero sum on every base cycle shorter than the proposed diameter. Count a witness only after constructing the cover and verifying its distance shells."
  }
}
