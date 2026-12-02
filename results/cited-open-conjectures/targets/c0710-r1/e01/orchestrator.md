{
  "action": "extremes",
  "reason": "It suffices to test the last N on each plateau of Q(N;24,1): the benchmark stays constant across the plateau, while every competitor's count is nondecreasing. These endpoints are therefore the sharpest tests.",
  "hypothesis": {
    "idea": "A residue class with an unusually tight cluster of square roots may beat 1 mod 24 at a plateau endpoint, even if its long-run square density is lower.",
    "why": "For fixed q>0 and k, minimize the span of k consecutive squares in one residue class. Only starting roots 1 through q need testing for positive squares: if the first root exceeds q, subtracting q from every root preserves the square residue and strictly shortens the span.",
    "compute": "Generate plateau endpoints N>=6 from the ordered positive roots of x²≡1 mod 24. At each endpoint set k=Q(N;24,1)+1. Scan all square residues for small q, then prioritize larger multiples of 24 with several distinct small prime factors. For each starting root x in one period, find the kth root y counting x first, extending into later periods as needed. A hit is y²−x²≤(N−1)q. Report (N,q,a=x²), the k roots and their progression indices, and the exact benchmark count. Test x=0 separately and flag any hit that depends on counting zero."
  }
}
