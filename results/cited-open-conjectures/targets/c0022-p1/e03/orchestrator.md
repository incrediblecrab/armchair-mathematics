{
  "action": "extremes",
  "reason": "The missing test is a systematic comparison on realized graphs. Start with diameter 5, where only distance 3 can win, then screen catalogued larger diameters for the ratio max(interior scores)/max(endpoint scores) closest to or above 1.",
  "hypothesis": {
    "idea": "Antipodal double covers are a targeted place to look: when the antipodal involution acts as −1 on the θ₁-eigenspace, the last three scores can be compared using only the first two cosines.",
    "why": "In that case u_{d-s}=−u_s. Writing ρ=θ₁/k, distance d−2 beats both endpoints exactly when 2(d−2)²>d²(1+u₂) and (d−2)²(1+ρ)>(d−1)²(1+u₂). This distinguishes a genuine interior win from the observed drop at the last step.",
    "compute": "Screen documented realized arrays, including the Ivanov–Ivanov–Faradžev, Foster, and Biggs–Smith graphs. Isolate θ₁ as the second-largest root of the intersection matrix and compute the cosines by recurrence. Use the shortcut only after verifying antipodal reflection; for every array compare all eligible interior scores with both endpoints by exact algebraic sign tests. Retain the graph construction and the two strict score differences for any witness, or report the closest realized case if none wins."
  }
}
