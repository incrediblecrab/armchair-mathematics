{
  "action": "deepen",
  "reason": "Test nine-prime steps at every length, not just at N=57. There is a finite route: 13–23 hits have span at most 186, and from 24 hits onward a counting bound forces two short pairs to share a full split.",
  "hypothesis": {
    "idea": "No normalized step with exactly nine distinct primes beats the benchmark for any hit count m≥13.",
    "why": "The period bound gives m≤1024. For 13≤m≤23, deleting the smallest prime power forces a projected collision, so the existing nine-prime reconstruction applies with W≤b₂₃−1=186. For 24≤m≤1024 there are only 256 full split labels; it suffices to force 257 pairs of gap at most 512.",
    "compute": "For each m≥24 set W=b_m−1. For a trial gap L, put B=1+floor(W/(L+1)), k=floor(m/B), r=m mod B. Balanced occupancy of B bins guarantees B·binom(k,2)+kr short pairs; adjacent gaps alone guarantee m−1−floor(W/(L+1)). Verify that the larger bound exceeds 256 at L=512 for every m, then use the smallest sufficient L for each m. Enumerate repeated splits via C|A and P|D, retaining the zero-coefficient branches, and reuse the one-coordinate reconstruction for m≤23. For any surviving seed, report a counterexample only after listing m roots and verifying their exact index span is below b_m."
  }
}
