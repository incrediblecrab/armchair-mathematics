{
  "action": "team",
  "reason": "A deficit of at least four is equivalent to four exact integer moment equations. Reflection makes two equations vanish automatically, giving a practical search that complements unrestricted enumeration and a search for sparse families at larger n.",
  "hypothesis": {
    "idea": "Test three classes in parallel: unrestricted profiles at small n; reflection-symmetric profiles and, for odd n, reflection-complementary profiles; and reflected profiles supported on a few nearby pairs of layers at larger n.",
    "why": "Set M_j = sum_k (-1)^k binom(n,k)(2k-n)^j F(k). For n >= 4, degree at most n-4 is equivalent to M_0 = M_1 = M_2 = M_3 = 0. For a reflected profile, paired terms cancel whenever n+j is odd. For a reflection-complementary profile, use 2F-1 instead: paired terms cancel whenever n+j is even.",
    "compute": "Use meet-in-the-middle zero-sum searches on the four-component layer vectors and the two-component reflected-pair vectors. Independently, enumerate short offset patterns k=a+s and their reflections; divide the two surviving equations by binom(n,a), clear denominators, and seek integer solutions in n and a using the binomial ratios. Reject constants. For every hit, independently compute the Newton coefficients c_r = sum_{k=0}^r (-1)^(r-k) binom(r,k) F(k) and report n, the support, and the largest r with c_r nonzero."
  }
}
