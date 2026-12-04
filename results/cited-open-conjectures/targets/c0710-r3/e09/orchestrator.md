{
  "action": "synth",
  "reason": "The named survivor with no rank-one elliptic pair has a useful constraint: modulo 59, its full index set forces the slope into an infinity disk. Since 59 exceeds the index span, all 1,716 six-index curves have good reduction there. Only one needs to exclude that disk pair.",
  "hypothesis": {
    "idea": "Intersect the 115 survivors with the historical cuts, then use each remaining full pattern to force a prime and a six-index subset to exclude both infinity disks by Chabauty.",
    "why": "For the named pattern, let T={0,1,3,11,22,25} and let R be the squares modulo 59, including zero. The only u with u+T contained in R is 4; no u has u−T contained in R. The additional index 36 kills u=4 because 40 is not in R. Since −1 is a nonsquare modulo 59, this rules out both possible common square classes of the nonzero i−t for finite t=−a/q modulo 59. Thus any realization must reduce to infinity, independently of the size of q.",
    "compute": "For each remaining pattern, enumerate primes p>56 forcing t to infinity by this square-class test. Prioritize recurring six-subsets U and certify rank at most one for the Jacobian of y²=∏_{i∈U}(t−i) by 2-descent. At a forced prime, test whether an annihilating differential is nonzero modulo p at both infinities. If so, each disk contains only its known rational infinity, excluding the pattern at every height. Report which patterns are excluded and which remain unresolved."
  }
}
