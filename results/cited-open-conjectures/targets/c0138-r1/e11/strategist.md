[
  {
    "idea": "Test the quintic milestone where q and k share a large factor: q/gcd(q,k) ≤ 16.",
    "why": "Writing q=tv and k=hv with gcd(t,h)=1 gives kq^5=h·t^5·v^6. This turns the search into near coincidences between a fifth power and a scaled sixth power, without fixing the defect or the prime support. The shared factor does not discount P.",
    "compute": "Set H=10^32. For 100001≤q≤158489 and each divisor t≤16 of q, put v=q/t. Enumerate h coprime to t with 10^6<hv≤floor(H/q^5). Set k=hv, T=kq^5, and test the integer fifth root of T and its successor as p; a winner must be one of these by the logged Legendre bound. Require p^5≤H. For this and the following searches, certify any hit by reporting (s,p,q,k,d), gcd(p,kq)=1, k not an s-th power, and the positive integer min(p^s,kq^s)^2−(|d|pkq)^3. Certify convergence by (2pq−1)^s<k(2q^2)^s<(2pq+1)^s.",
    "progress_signal": "Report the number of distinct (q,k) tested and the largest exact R. A null result excludes every quintic witness through c=10^32 with q/gcd(q,k)≤16 when combined with the log."
  },
  {
    "idea": "Look for a quartic defect that occurs twice for the same k: first at an integer u, then at a much larger fraction p/q.",
    "why": "If p^4−kq^4=u^4−k, the defect stays fixed as q grows. The identity p^4−u^4=k(q^4−1) lets us search for the second solution without choosing either k or d in advance. Nontrivial combinations of roots modulo different factors of q²+1 are the candidates missed by taking only p≡±u or ±uq globally.",
    "compute": "Take 100001≤q≤125000 and 9≤u≤24 with gcd(u,q²+1)=1. Factor q²+1 once per q. Modulo each odd prime-power factor, the four possible residues for p are u times {1,−1,q,−q}, since q²≡−1 there. Combine them independently by CRT, imposing odd parity if 2 divides q²+1. Every winning p satisfies q<p<q², so each residue supplies at most one candidate. Test q^4−1 | p^4−u^4, recover k by exact division, and apply the certificate for k>5000.",
    "progress_signal": "Count nontrivial CRT candidates that give integral k and pass coprimality, then report their best exact R. A null result excludes the specified repeated-defect family, not quartics with unrelated defects."
  },
  {
    "idea": "Close the untested septic case D≥2q for q≤4096 by sieving numerators rather than lifting prescribed defects.",
    "why": "For a winner, D³p³k<q^11 and nearest-integer rounding gives k>p^7/(2q^7). Thus D≥2q forces 4p^10<q^15, while p>q gives D³<q^8. These bounds make an all-defect search feasible even though enumerating D individually is expensive.",
    "compute": "For each 2≤q≤4096 enumerate q<p with 4p^10<q^15. Put B=floor_cuberoot(q^8−1). Reject p unless its seventh power modulo q^4 is within B of zero in either direction. To sieve cheaply, write p=r+hq: for fixed r, (r+hq)^7 modulo q^4 is cubic in h, so three finite-difference additions advance it. For survivors compute the nearest k to p^7/q^7 by integer division, retain D≥2q, and apply the certificate.",
    "progress_signal": "Report the modular survivor count and the number passing the exact inequality. Zero wins, together with the existing D<2q result, excludes every septic radicand for q≤4096 with no height or defect cap."
  }
]
