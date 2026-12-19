{
  "action": "deepen",
  "reason": "The last round found a genuine last-step drop at diameter seven, but did not report a systematic scan of realized graphs. An antipodal identity gives a sharp filter for that scan.",
  "hypothesis": {
    "idea": "Test whether a catalogued distance-regular graph has an interior score strictly above both endpoints, prioritizing antipodal double covers of diameter at least seven.",
    "why": "For an antipodal r-cover, the distance-matrix identities give u_{d-j}=−u_j/(r−1) for j<d/2 at θ₁. Strict cosine decrease then gives u_j>0 there. Thus R_{d-j}/R_d=r(1−j/d)²/(r−1+u_j), ruling out every interior winner when d²≤4r(d−1). At the first surviving case, r=2 and d=7, only distance 5 can win, and it wins exactly when 49u₂<1 and 36(1+u₂)<25(1+u₁).",
    "compute": "Enumerate realized diameter-at-least-five arrays from Brouwer’s tables and DistanceRegular.org, recording a construction or existence reference for each. Apply the antipodal filter where justified; retain primitive graphs too. For each survivor, isolate the second-largest root of the intersection tridiagonal matrix and compare every eligible interior score with both endpoints by exact algebraic signs. Return an explicit witness if found; otherwise report catalogue coverage and the realized graph closest to a strict reversal."
  }
}
