# Gopalan–Servedio: is Σᵢ f̂(i) = O(√deg f)?

**Short answer:** I don't know of a definitive resolution. I can't confidently say it has been proved or disproved, and I won't name a resolving paper, authors or year, because I'd be guessing.

## The question
For f: {−1,1}ⁿ → {−1,1} of degree d, is

  Σᵢ f̂(i) ≤ O(√d)?

It appears in O'Donnell's list of open problems in analysis of Boolean functions (circa 2012), attributed to Gopalan and Servedio. It is motivated by learning monotone or low-degree functions. For monotone f, Σᵢ f̂(i) equals the total influence.

## What I'm fairly confident is known (elementary bounds)
- **Upper bound d.** Σᵢ f̂(i) ≤ Σᵢ Inf_i(f) = I[f] ≤ deg f. So the trivial bound is O(d), not O(√d).
- **Upper bound √n.** By Cauchy–Schwarz and Parseval, Σᵢ f̂(i) ≤ √n. Combined with Nisan–Szegedy (a degree-d function depends on at most about d·2^(d−1) variables), this gives only an exponential-in-d bound. That is worse than d.
- **√d would be tight.** Majority on d variables has degree d and Σᵢ f̂(i) = Θ(√d). So the conjecture asks whether majority-like functions are extremal.

## Partial progress (uncertain recollection)
I have a vague memory of follow-up work improving on the trivial O(d) bound. This may have come through Bernstein/Markov-type polynomial inequalities on the Hamming cube, or results for special classes such as monotone functions. I'm not confident about the specific bounds, authors or dates, so please treat this as unverified.

## Bottom line
To my knowledge, the question was open as of the 2012 list. I can't reliably tell you whether it has since been settled. Checking the arXiv for "Gopalan Servedio" together with "degree-1 Fourier weight" or "sum of linear coefficients", or the updated list on O'Donnell's site, would answer this definitively.

CUTOFF: June 2026 (stated cutoff; my practical knowledge of niche results is likely thinner for the final year or so)
