{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but contiguous coverage ends at 1,000,000. Testing the eight surviving residue classes through 100,000,000 would close that gap without assumptions about the factorization of 10n+1.",
  "hypothesis": {
    "idea": "Every remaining target through 100,000,000 is represented. Test small |x| in bulk, then check each survivor exactly rather than treating a failed cutoff as a gap.",
    "why": "For m=n−2A(x)≥0, m=A(y)+A(z) if and only if 20m+1 is a sum of two squares. Indeed, 40m+2=2(20m+1); multiplying by 2 preserves the two-square criterion, and in any representation of 40m+2 both coordinates are odd with squares 1 modulo 5, so their signs can be chosen to make them 1 modulo 10.",
    "compute": "Set N=100000000 and A(k)=k(5k+1)/2. Build the exact bitset of pair sums A(y)+A(z)≤N and shift it by 2A(x) for |x|≤32. For each uncovered target in the eight surviving classes, continue in increasing |x|, testing 20(n−2A(x))+1 by the two-square criterion for every x with 2A(x)≤n until a witness is found or the range is exhausted. Report coverage and the largest minimum |x|. For any gap, independently certify t=20n+2 by listing, for every 0≤w≤floor(√t/5), a prime q≡3 mod 4 and its exact odd valuation in t−25w²."
  }
}
