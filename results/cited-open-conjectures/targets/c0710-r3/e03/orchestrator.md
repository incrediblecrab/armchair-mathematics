{
  "action": "deepen",
  "reason": "Search by square indices rather than by modulus. For 13≤m≤24, any winning window has four consecutive hits spanning at most ⌊3(b_m−1)/(m−3)⌋≤29 indices: summing all four-hit spans counts each gap at most three times. This gives a finite list of seeds independent of q, without relying on the reported sweep.",
  "hypothesis": {
    "idea": "A rational point on a four-square seed curve may yield a progression with enough additional squares to win. Test seeds 0<i<j<d≤29, requiring 1+iλ, 1+jλ and 1+dλ all to be rational squares.",
    "why": "Dividing by the nonzero square at the first seed hit gives exactly this normalization. Each seed defines a genus-one curve with a known point at λ=0; other rational points can give large moduli while preserving the four hits.",
    "compute": "Allocate 48 runs, processing seeds in increasing d. Test torsion points and bounded combinations of available elliptic-curve generators. For each distinct λ=u/v>0 in lowest terms, find every n in [−209,209] for which v²+nuv is an integer square. For each m=13,…,24, test whether m hits span fewer than b_m indices. If so, report the first hit L, a=v²+Luv, q=uv, N=b_m and the exact square indices. The two-sided scan suffices because b_24−1=209. Record generator and height limits; a negative search is not an exclusion of all rational points."
  }
}
