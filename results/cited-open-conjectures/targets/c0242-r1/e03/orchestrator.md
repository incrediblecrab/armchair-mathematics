{
  "action": "deepen",
  "reason": "The reported dense searches all restricted the profile. A prime-power sieve can test unrestricted profiles by exposing bits from the two ends of the grid, without assuming reflection, periodicity, or sparse support.",
  "hypothesis": {
    "idea": "Search for a counterexample among unrestricted profiles just above n=8192, starting with n=8194. Use consecutive prime powers to prune assignments to the outer bits before searching the center.",
    "why": "Put m=n−3. For each prime power h=p^a with n/2<h≤m, write r=m−h. Since (1−X)^m≡(1−X^h)(1−X)^r modulo p, the four necessary window equations imply Σ_{i=0}^r (−1)^i C(r,i)[F(s+i)−F(h+s+i)]≡0 mod p for s=0,1,2,3. These involve only the outer n−h+1 bits on each side. At n=8194, h=8191 gives the exact starting constraints F(s)=F(8191+s) for all four shifts.",
    "compute": "Process h in decreasing order, fixing F(0)=0 by complementation. For each surviving assignment, enumerate extensions on the left and right separately and join equal four-residue signatures; retain every match. Finish a short remaining center by meet-in-the-middle on the four exact integer window sums. For any nonconstant hit, output the selected weights and the highest nonzero Newton coefficient together with all higher coefficients. If a join exceeds budget, report the last completed shell, not an exclusion; try the next eligible n with smaller shell gaps."
  }
}
