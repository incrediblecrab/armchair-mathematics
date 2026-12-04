{
  "action": "team",
  "direction": "bound",
  "reason": "The verified bound is still κ = 0. Revisit the off-diagonal at θ = 499/1000: the earlier gap estimate used a shorter mollifier than necessary. A tighter product cutoff leaves a power saving even at the length used by the certified 1/3 calculation. Keep the independent κ ≤ 1 direction active.",
  "hypothesis": {
    "idea": "Split into three Lean targets: the off-diagonal estimate, the approximate-functional-equation weight bounds it needs, and a finite-height zero certificate for the ceiling.",
    "why": "For h,k ≤ T^0.499 and mn ≤ T^1.001, put x = hm and y = kn. If 1/2 ≤ x/y ≤ 2, then max(x,y) ≤ √2 T^0.9995. Distinct integers therefore give T|log(x/y)| ≥ T^0.0005/√2. Outside that ratio range the gap is already at least log 2. This applies to the dual sum after interchanging m and n.",
    "compute": "1. Prove the gap and sum the dyadically smoothed off-diagonal: 6000 integrations by parts give O(T^-3) per normalized integral, against O(T^1.999 log T) tuples. 2. Independently derive uniform scaled t-derivative bounds through order 6000 for both Mellin weights at shifts O(1/log T), and bound the discarded mn > T^1.001 tail by contour shift. 3. For the ceiling, target Rouché at s₀ = 1/2 + 14.134725i: certify |ζ(s₀)| < 10^-5, |ζ′(s₀)| > 1/2 and sup |ζ| ≤ 100 on the radius-1/4 disk by Euler–Maclaurin. On radius 10^-4 the Cauchy Taylor remainder is then below 1.7·10^-5, enough for linear dominance. This certificate would supply a zero, not a density estimate."
  }
}
