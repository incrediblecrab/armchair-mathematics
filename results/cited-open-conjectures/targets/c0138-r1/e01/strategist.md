[
  {
    "idea": "Search small radicands for an exceptional next continued-fraction coefficient, starting at degree 4.",
    "why": "Write M=min(p^s,kq^s) and R=M²/(|d|pkq)³. Degrees 2 and 3 cannot win: M²≤k(pq)^s≤P³. At higher degrees, a large next coefficient can make |d| unusually small even at a denominator too large to scan directly.",
    "compute": "For 4≤s≤10 and 2≤k≤5000, skip perfect s-th powers and enumerate convergents through q=10^7. Bracket k^(1/s) by adjacent dyadics using an integer s-th root; refine until both endpoint continued fractions agree through the first denominator above the cutoff. Keep pq>1 and gcd(p,k)=1; compare R by integer arithmetic.",
    "progress_signal": "Recover the control (s,k,p,q)=(5,109,23,9), with R=6436341²/45126³. Report the largest certified R by degree. Only a positive integer margin M²−P³ is a counterexample."
  },
  {
    "idea": "Prescribe a tiny signed defect and look for a small numerator on a nontrivial modular-root branch, letting the radicand emerge.",
    "why": "A solution of p^s≡d mod q^s gives k=(p^s−d)/q^s without bounding k beforehand. Only the least positive representative can win: R>1 implies |d|<M, p^s<2kq^s and |d|³p³k<q^(2s−3), hence p<q³<q^s for q≥2 and s≥4.",
    "compute": "Take 4≤s≤9, 1≤|d|≤8 and 2≤q≤20000 with prime factors at most 67. Skip gcd(q,d)>1. Cache all unit roots modulo each prime power dividing q^s, retaining singular Hensel branches, then combine by CRT. For each representative p<q³, require k≥2, k not a perfect s-th power, and gcd(p,kq)=1. Test M²>P³ exactly.",
    "progress_signal": "Track the best R with k>5000 to measure coverage beyond the radicand scan. For a hit, output (s,k,p,q,d), the positive margin, and the integer Legendre certificate (2pq−1)^s<k(2q²)^s<(2pq+1)^s."
  },
  {
    "idea": "Search sparse factored integers T for a nearby perfect power p^s, extracting the best denominator from T rather than prescribing k or d.",
    "why": "Several prime valuations of T can jointly supply a large q^s. For fixed T=kq^s and p, the largest admissible q minimizes P because kq=T/q^(s−1). Only the two integers bracketing T^(1/s) need testing: a hit forces |p−T^(1/s)|≤|d|/(sM^(1−1/s))<M^(1/s−1/3)/(spkq)≤1/(2q).",
    "compute": "Enumerate T≤10^36 supported on at most three primes from {2,3,5,7,11,13,17,23,31,109}. For 4≤s≤12 set q=∏ℓ^floor(vℓ(T)/s) and k=T/q^s. Skip q=1 or k=1. Test p=floor(T^(1/s)) and p+1 by integer roots, requiring gcd(p,T)=1. No factorization of the resulting defect is needed.",
    "progress_signal": "Report the maximum exact R separately for k>5000 and |d|>8: this slice is missed by both preceding searches. For any R>1, retain the factorization of T, the positive margin and the Legendre certificate; a maximum below 1 excludes only the enumerated slice."
  }
]
