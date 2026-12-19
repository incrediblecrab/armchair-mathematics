[
  {
    "idea": "A small radicand has a convergent immediately before an exceptionally large partial quotient.",
    "why": "Write M=min(p^s,kq^s) and P=|d|pkq. Since M²≤k(pq)^s, a hit requires (pq)^(s−3)>k²|d|³, ruling out s≤3 outright. A hit also forces q²|k^(1/s)−p/q|≤q|d|/p^(s−1)<1/(k p^(s/3)). This favors modest k and p and guarantees convergence by Legendre's criterion.",
    "compute": "For s=4..12 and k=2..2048, skip perfect s-th powers and enumerate convergents through q≤2^22. Use dyadic rational brackets for k^(1/s) obtained by integer roots; refine until the endpoints share a continued-fraction prefix reaching past the denominator cap. For pq>1 and gcd(p,k)=1, compute d, M, P and M²−P³ exactly.",
    "progress_signal": "The scan must recover (s,k,p,q)=(5,109,23,9) with d=2, M=6436341 and P=45126 as a non-hit. Report any positive margin with its convergent prefix; otherwise record the largest exact M²/P³ per degree."
  },
  {
    "idea": "A tiny signed defect occurs for a larger radicand because modular roots combine to give an unusually small numerator.",
    "why": "Fixing d keeps its cost in P small without bounding k. For composite q, different choices of local roots can yield a small positive CRT representative p. At a hit, P<M≤kq^s implies |d|p<q^(s−1), so no translate beyond the least positive representative can win.",
    "compute": "For s=4..8, q=2..4096 and 1≤|d|≤16 with gcd(d,q)=1, solve x^s≡d mod q^s. Cache roots modulo each prime power dividing q^s, retaining all valid lifts at primes dividing s, then combine by CRT. For each representative p passing the size bound, set k=(p^s−d)/q^s. Require k≥2, k not a perfect s-th power and gcd(p,k)=1; test M²>P³.",
    "progress_signal": "Track the best exact M²/P³ for k>2048 separately. A witness consists of (s,k,p,q,d,M,P), a positive M²−P³, and the integer Legendre certificate (2pq−1)^s<k(2q²)^s<(2pq+1)^s."
  },
  {
    "idea": "A term supported on 2, 3 and one other prime lies unusually close to a pure power, even outside the tiny-defect search.",
    "why": "Fix U=kq^s rather than k or d. The largest q with q^s dividing U minimizes kq=U/q^(s−1), hence minimizes P for fixed U,s,p. If that choice gives k=1, every representation gives a rational root. Otherwise any strict hit at the minimizing presentation is automatically a convergent by the error bound above.",
    "compute": "Enumerate distinct U=2^i 3^j r^h≤2^128 with nonnegative exponents and prime 5≤r≤127. For s=4..16, extract q=∏ℓ^floor(vℓ(U)/s) from the known factorization and set k=U/q^s. Skip q=1 or k=1. Test the floor and ceiling of U^(1/s) by integer roots, requiring gcd(p,U)=1. These exhaust possible winning numerators because a hit forces |p−U^(1/s)|<1.",
    "progress_signal": "Record the largest exact M²/P³ both overall and outside the first two search boxes. A positive margin needs the explicit parameters and powered Legendre comparison; a nonpositive maximum excludes only this bounded sparse family."
  }
]
