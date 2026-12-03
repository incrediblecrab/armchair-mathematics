{
  "action": "deepen",
  "reason": "8196 is the only unresolved dimension from 8194 through 8200. Its order-8196 difference reduces the unrestricted search to four stride patterns before the prime sieve starts, without assuming reflection symmetry.",
  "hypothesis": {
    "idea": "Test whether the four stride patterns at n=8196 admit any nonconstant completion with deficit at least four.",
    "why": "Use the established normalization F(4096)=…=F(4100)=0 and set H_k=F(k)+F(8196−k). For (a,b,c,d,e,f)=(H_0,H_683,H_1366,H_2049,H_2732,H_3415), the order-8196 difference modulo 683 gives a−12b+66c−220d+495e−792f≡0. The only tuples in {0,1,2}^6 satisfying it are (0,0,0,0,0,0), (1,2,2,0,0,1), (0,1,1,2,1,1), and (1,0,2,2,2,0). In particular H_0≤1, so the alternating tail seed uvuvuv is either 000000 or, up to reflection, 010101.",
    "compute": "Verify the four tuples by enumerating all 729 possibilities, then run the even H-prefix sieve separately on each, enforcing H_{2731+i}=H_{2734−i} for i=0,…,3 from the interior equalities. Prune also modulo 8: (1−z)^8192≡(1+z^2048)^4, so the four order-8193 windows, after tail cancellation and center normalization, force F(2048+i) XOR F(6144+i) to be constant for i=0,…,4. Thus H_2048,…,H_2052 is either palindromic or sums to 2 with its reversal at every position. For surviving H profiles, resolve the orientations of H_k=1 using the odd moment rows. Certify any nonconstant survivor by listing its support and computing all four order-8193 windows exactly; claim exclusion only if every branch is exhausted."
  }
}
