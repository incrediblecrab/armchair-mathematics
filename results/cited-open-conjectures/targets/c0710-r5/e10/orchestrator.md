{
  "action": "deepen",
  "reason": "The period bound and the pair-split reconstruction together give a finite all-length test for steps with at most eight distinct primes. The key saving is that the two colliding pairs can be chosen with short index gaps even when the full window is long.",
  "hypothesis": {
    "idea": "Test whether any normalized step with s ≤ 8 distinct prime factors wins at any unresolved benchmark plateau, without imposing a cutoff on q.",
    "why": "For q > 10^6 a win requires m ≤ ρ ≤ 2^(s+1). Set G = 2^s. Partition the b_m indices into bins of G+1 consecutive indices. For each 13 ≤ m ≤ 2^(s+1), verify that distributing m hits as evenly as possible among ceil(b_m/(G+1)) bins gives more than 2^(s−1) within-bin pairs. Each such pair has gap ≤ G, so two share a split. The exception to this count is s=8, m=13..16: there the entire span is below G, and the 13-label code argument already forces a collision.",
    "compute": "Work separately by s. Enumerate distinct (k1,l1),(k2,l2) with gi=ki*li ≤ G. Write A=k2²−k1², D=l2²−l1² and M=2(g2−g1+2h). The split equation is A*P²−M*P*C+D*C²=0. Since gcd(P,C)=1, enumerate P dividing |D| and C dividing |A| rather than scanning h. If A or D vanishes, the missing divisor bound is |M| ≤ 4*(b_(2^(s+1))−1)+2G. Filter by integral h, parity and exact prime count; deduplicate (q, square residue) seeds. For each seed test consecutive-root windows, including period crossings. Certify any win with N=b_m, a equal to the first root squared, and the explicit hit indices; otherwise report exclusions by s."
  }
}
