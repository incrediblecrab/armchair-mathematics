{
  "action": "deepen",
  "reason": "The proposed ten-factor search can cover eleven sign coordinates without increasing the numerical scan. The remaining check is whether the existing reconstruction counted every placement before filtering by factor count.",
  "hypothesis": {
    "idea": "At N=100, no progression with gcd(a,q)=1 beats 16 squares if q has at most eleven odd prime factors counted without multiplicity, counting one additional coordinate when 16 divides q.",
    "why": "Encode 17 roots by their local signs and pad to eleven bits. Some pair has Hamming distance at most 4 or at least 8. Otherwise appending parity gives 17 sign vectors of length 12 at distances 6 or 8. Their Gram matrix G has diagonal 12 and off-diagonal entries 0 or −4, so tr(G²)=192·17−4||Σv||²≤192·17. But rank(G)≤12 forces tr(G²)≥(12·17)²/12, a contradiction.",
    "compute": "Let D be the coordinates where that pair differs. If |D|≤4, take its root difference and the difference of another pair agreeing on D (17 roots, at most 16 bins). If |D|≥8, take its root sum and the difference of another pair agreeing on the complement (at most 8 bins). Distinct endpoint pairs rule out a polynomial identity. Verify q divides 2uw for these two quantities: each odd prime power divides its assigned quantity; for 2^t exactly dividing q with t≥4, use the root sign modulo 2^(t−1) as the extra bit. After reversal to q>0, s=2uw/q is therefore an integer from 1 to 396. Audit the existing scan over that range, especially linear cases and placement counts before any nine-factor filter. If coverage is complete, the benchmark (24,1) makes the family maximum exactly 16."
  }
}
