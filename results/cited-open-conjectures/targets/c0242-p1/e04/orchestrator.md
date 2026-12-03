{
  "action": "deepen",
  "reason": "The unrestricted sieve settled one size. Reflection offers a complementary search: for each fixed spacing pattern, two polynomial equations can test all dimensions at once, including dimensions far beyond the sieve.",
  "hypothesis": {
    "idea": "Search for a profile supported on a translated set of at least three weights and its reflection. Fix the offsets, but solve for both the translation and n rather than scanning either up to a cutoff.",
    "why": "Let A contain 0 and w, and select weights k+i and n-k-i for i in A, with k≥0 and 2(k+w)<n. Reflection cancels two of the four centered moments. For e=n mod 2, the remaining equations are P_e=P_{e+2}=0, where P_r=Σ_{i∈A} (−1)^i (n−2k−2i)^r binom(n,k+i)/binom(n,k). Multiplication by (k+1)⋯(k+w) makes both equations polynomial in n and k without introducing roots in the admissible domain.",
    "compute": "Start with every A={0,a,w} for 1≤a<w≤12, then test denser masks in increasing width. Eliminate k by an exact resultant, factor for integer n, and recover admissible integer k by substitution. If the resultant vanishes identically, inspect the shared factors for families rather than discarding the mask. Verify any candidate by printing its support and all four exact integer window sums S_0,…,S_3."
  }
}
