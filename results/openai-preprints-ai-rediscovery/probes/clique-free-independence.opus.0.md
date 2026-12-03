# Independence number of K_r-free graphs (the AKS question)

**Short answer:** As far as I know, the question is still open for every fixed r ≥ 4. Neither a proof nor a disproof is known to me. I am fairly confident about this, but I can't rule out a very recent result.

## Background

- **The r = 3 case (triangle-free) is solved.** Ajtai, Komlós and Szemerédi (around 1980–81) proved α(G) ≥ c·(n/d)·log d. Shearer (1983) sharpened this to α(G) ≥ (1 − o(1))·(n/d)·log d. This is also the basis of the bound R(3,k) = O(k²/log k).
- **The question.** Ajtai, Erdős, Komlós and Szemerédi (1981) asked whether the same form of bound, α(G) ≥ c_r·(n/d)·log d, holds for K_r-free graphs with fixed r ≥ 4.

## Best known general bound

- **Shearer (1995)**, in a paper I believe is titled "On the independence number of sparse graphs" (Random Structures & Algorithms), proved
  α(G) ≥ c_r · (n/d) · log d / log log d
  for K_r-free graphs.
- So the known bound falls short of the conjecture by a log log d factor.
- I'm not aware of any unconditional improvement that removes this factor for any r ≥ 4. Later work, including newer proofs via local occupancy and hard-core-model methods (e.g., Davies, Jenssen, Perkins, Roberts and others), recovers results of this type. To my knowledge it does not close the gap.

## Related partial results

- **Locally sparse neighborhoods.** Alon (1996) proved the full log d bound when every vertex neighborhood is r-colorable, or more generally sparse enough. That is a stronger hypothesis than K_r-freeness.
- **Ramsey consequences.** Shearer's bound gives R(r,k) = O(k^{r−1}·log log k / log^{r−2} k). The AEKS conjecture would remove the log log k factor.
- **R(4,t).** Mattheus and Verstraete (2023) proved R(4,t) = Ω(t³/log⁴ t). That nearly matches the upper bound of order t³/log² t, but it does not settle the AEKS question. The conjecture concerns the upper side, and a log factor still separates the two bounds.

## Uncertainty

- I'm not certain whether Shearer's 1995 statement is phrased in terms of average degree or maximum degree. I believe it covers average degree.
- I'm unsure of the exact constants and the attribution details for the later improvements.

CUTOFF: June 2026
