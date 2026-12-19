{
  "action": "team",
  "reason": "At corank five, a failure has a precise signature: a positive point two ranks above a zero start, but no positive cover of that start. All longer upward reflection edges land at corank at most two, where defect is zero. This makes two new corank-five searches cheap enough to run alongside the affine G₂ corank-six search.",
  "hypothesis": {
    "idea": "Test ordinary lookup with J empty in three regimes: affine G₂ at corank six, affine C₃ (diagram 4–3–4) at corank five, and the hyperbolic (4,6,2) triangle at corank five without restricting tops or starts to parabolic maxima.",
    "why": "G₂ at corank six is the first untested depth where a positive point three ranks above the start can be a nonneighbor. C₃ tests whether a fourth generator separates a hidden positive point from all detecting covers. The hyperbolic triangle already produced zero–zero–positive paths, but only parabolic maxima were tested as starts.",
    "compute": "Enumerate tops by increasing length. Build the top five or six ranks by cover deletion, then recover every reflection edge within those ranks by single-letter deletions from a reduced word for each upper endpoint, retaining nonreduced products. Compute q_w(v) as upward degree minus corank. At corank five, work backward two covers from each positive corank-three point; at corank six, test the full upward star. For any hit, independently reconstruct [e,w] by subwords and report reduced words for w,x,z and the exact degree of x, z, and every upward reflection neighbor of x. For a negative scan, report the actual length cutoff."
  }
}
