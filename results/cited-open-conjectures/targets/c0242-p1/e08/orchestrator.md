{
  "action": "deepen",
  "reason": "Search even dimensions for reflection-symmetric profiles with arbitrary support. They can attain deficit exactly four, unlike odd-dimensional reflection-symmetric profiles, and the previous eight-jump cutoff leaves most of this binary search space untested.",
  "hypothesis": {
    "idea": "Test every even n in [8194,16384] not excluded by the prime bound for a nonconstant reflection-symmetric profile of deficit at least four, without bounding its number of jumps.",
    "why": "Write n=2s and normalize F(s)=0 by complementation. Reflection cancels the odd centered moments, so the exact test is T_0=T_2=0, where T_r=sum_{k<s} (-1)^k binom(n,k)(n-2k)^r F(k). Only one binary half-profile is needed; do not also fix F(0).",
    "compute": "For descending primes s<p<=n, put d=n-p. Lucas reduction gives two necessary prefix congruences: sum_{k=0}^d (-1)^k binom(d,k)(d-2k)^r F(k)=0 mod p for r=0,2. Extend surviving prefixes across each prime gap by splitting the new bits in half and matching pairs of residues. Enumerate the remaining center bits and check T_0,T_2 over the integers. For a nonzero survivor, return its reflected support and the four exact order-(n-3) differences; otherwise record the dimensions fully exhausted."
  }
}
