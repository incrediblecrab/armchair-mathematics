[
  {
    "idea": "Test descendants for which every DVV recursion pivot has a factor of p. Set s=(p−1)/2, g=1+ms, and start with m exponents all equal to d=3s+1. Replace j disjoint pairs (d,d) by (d−p,d+p).",
    "why": "The replacements preserve top degree and keep every exponent at least 2. The terminal factors 2aᵢ+1 in the DVV divisors are p, 3p, or 5p. At p=5 the last is 25. Varying j tests whether the extra factor survives when the exponents are no longer all equal.",
    "compute": "For (p,m)=(5,5),(5,6),(7,7), compute the reduced rational integral I for every 0≤j≤floor(m/2) by memoized DVV. The first three tuples are (7,7,7,7,7), (2,7,7,7,12), and (2,2,7,12,12), all in genus 11.",
    "progress_signal": "The conjectured exponent is m and the paper's upper bound is m+1 in every listed case. A nonzero residue of p^(m+1)I modulo p therefore certifies the exact exponent m+1; report the tuple and reduced fraction."
  },
  {
    "idea": "Look for excess at a resonant number of markings rather than a particular exponent pattern: test (g,n,p)=(10,6,5),(20,11,5),(21,8,7).",
    "why": "The connected n-point KdV recursion divides by 2g+n−1, which is respectively 25, 50, and 49. An integer-weighted sum can detect an uncancelled pole across many exponent patterns in one computation.",
    "compute": "Evaluate the ordinary descendant polynomial F(g,n)=Σ I(a)∏xᵢ^aᵢ by the Liu–Xu n-point recursion over exact rationals. Use weights (1,2) with multiplicities (3,3), then (1,2,3) with multiplicities (4,4,3) and (3,3,2), respectively. Cache by genus and weight multiplicities, counting labeled splits with binomial coefficients. Each total weight is a p-adic unit.",
    "progress_signal": "If νp(F)<−floor(2g/(p−1)), an eligible witness exists with at most n marks: string and dilaton reduce exponents 0 and 1 using integer coefficients. Recover it by checking partitions of 3g−3 of length at most n, adding 1 to each part. A non-hit rules out only that weighted sum."
  },
  {
    "idea": "Test for a deficit where the prediction first rises to a new value: (g,p)=(12,7) and (15,11), with predicted exponents 4 and 3.",
    "why": "In both cases 2g is exactly a multiple of p−1 and q=2g/(p−1)<p. Thus νp(T₂g)=q: excess is impossible, but the pure descendants might all miss the new power that Hodge integrals attain.",
    "compute": "Enumerate all partitions b of 3g−3 and compute I(b+1) by exact DVV, adding 1 to every part. These are all eligible top-degree tuples up to permutation: 10,143 and 53,174 cases respectively. Accumulate G=gcd(T₂g, {T₂g·I(b+1)}), whose inputs are integers by Theorem 1.4.",
    "progress_signal": "The exact certificate is Dg=T₂g/G. If p divides the completed gcd, the pair is a counterexample by deficit. Conversely, stop at the first scaled integral not divisible by p: that single tuple and the upper bound prove the conjecture for the pair."
  }
]
