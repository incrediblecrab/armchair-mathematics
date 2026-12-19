{
  "action": "deepen",
  "reason": "The evidence favors positivity, but the all-k result for μ=(4,3,2) covers only three targets. One computation of its full Schur expansion can test every remaining target at every k, rather than sampling more shapes at fixed k.",
  "hypothesis": {
    "idea": "Every λ≤(4,3,2) passes the coefficient test for all k. Use the actual q-degree of each numerator to make the infinite search finite.",
    "why": "Write Nᵢⱼ=[qⁱtʲsλ]Jμ and I=max{i:Nᵢⱼ≠0 for some j}. For k>I, write d=mk+r with 0≤r<k. Then i+kj≤d includes every term with j<m, exactly the terms with i≤r at j=m, and none with j>m. Reciprocity reduces the search to d≤8k, so only m=0,…,7 and the single boundary d=8k are needed.",
    "compute": "Extract all Nᵢⱼ in one standard-filling enumeration; skip identically zero numerators. Test k=1,…,I directly. For k>I compute the exact sum Σ_{i+kj≤d} Nᵢⱼ binom(d−i−kj+8,8). For each fixed r<I set k=I+1+y; for r≥I set r=I+x and k=I+x+1+y. On each region the sum is a polynomial of total degree at most eight, so its binomial-basis expansion is exact from forward differences through order eight. Nonnegative differences certify the region. A negative difference alone proves nothing: only report a witness after finding an explicit negative total and independently reproducing it by (2.1)."
  }
}
