[
  {
    "idea": "Search for five occupied layers in odd dimension, with no reflection symmetry. Five is the minimum possible: any four distinct moment columns are linearly independent.",
    "why": "For support k₀<⋯<k₄, let Dᵢ=∏_{j≠i}|kᵢ−kⱼ|. The four moments vanish exactly when all four gaps are odd and all five integers C(n,kᵢ)Dᵢ are equal. This follows from the one-dimensional Vandermonde nullspace. Unlike the reflected five-layer search, neither the center nor a mirror pair is prescribed.",
    "compute": "Take the first 16 odd n≥9001 with no prime in [n−2,n+1]. Try gaps h·(g₁,g₂,g₃,g₄), with odd 1≤h≤95 and each gᵢ in {1,3,5,7,9}; discard palindromic gap tuples. For each shape, C(n,k₁)/C(n,k₀) strictly decreases as k₀ increases, so binary-search for equality to D₀/D₁ by integer cross-multiplication. Only at that unique possible placement test the other three products.",
    "progress_signal": "Record how many placements equalize three, four, or five products. Five gives an explicit support: report n, its five layers, and the four integer zeros. As an independent check, M₄ must equal (−1)^k₀ C(n,k₀)D₀, certifying deficit exactly four."
  },
  {
    "idea": "At n=32767 and 65535, search dense profiles made by switching a binary-digit parity on the intersection of two digit-parity conditions.",
    "why": "Here n=2ᵈ−1, so reflection complements every digit of k. Write χₐ(k)=(−1)^popcount(a AND k). For even-weight masks a,u,v, define y(k)=χₐ(k)(−1)^(Bᵤ(k)Bᵥ(k)), where Bᵤ=(1−χᵤ)/2. Then y is reflection-symmetric and F(k)=(1+(−1)^k y(k))/2 is anti-palindromic and nonconstant. The odd centered sums of y vanish automatically. This uses the full digit word, not a reflected sparse kernel or a congruence modulo a power of two.",
    "compute": "For j=0,2, Walsh-transform C(n,k)(n−2k)^j modulo 1000000007 to obtain Wⱼ(a) for every mask. Try every even-weight a, every weight-two u containing the top bit, and every weight-two v disjoint from u. Twice the required signed sum is Wⱼ(a)+Wⱼ(a XOR u)+Wⱼ(a XOR v)−Wⱼ(a XOR u XOR v). This costs fewer than 63 million mask triples across both dimensions. Recheck joint modular zeros over the integers.",
    "progress_signal": "An exact zero for j=0 is a nontrivial symmetric bisection of the binomial row; j=2 tests whether it also bisects the squared centered weight. If both vanish, report (n,a,u,v) and recompute M₀ through M₃ directly from the binary F. No joint modular survivor excludes the entire stated mask family."
  },
  {
    "idea": "Search even dimensions for a profile that is periodic only in the center, zero in both tails, and freely adjustable across the two reflected transition regions.",
    "why": "For n=2m and odd P, the periodic profile H(k)=1 if P divides k−m, zero otherwise, has |M₀(H)|≤(2 cos(π/(2P)))^n by the roots-of-unity filter. This gives an arithmetic scale for where changing a pair of layers can offset its residual. Truncating the tails and freeing the transition bits permits repairs unavailable to a globally periodic support. Reflection preserves the vanishing of both odd centered moments.",
    "compute": "Use P=7,11 and the first eight even n≥8266 with no prime in [n−2,n+1]. Compute b as the least k≤m with 2C(n,k)≥|M₀(H)|. On the left half, try 30 free consecutive layers starting at b−22, b−15, or b−8; set F=0 below them and F=H above them, then reflect. Each free k contributes 2(−1)^k C(n,k)(1,(n−2k)²). Match two lists of 2¹⁵ subset sums against the negative of the fixed core's moment vector; count the central layer only once.",
    "progress_signal": "Record transitions where a binary assignment cancels the exact mass residual, then test the squared-weight residual on that same assignment. A joint match specifies the profile by (n,P,start,30-bit mask); report its four original integer moments. An empty join excludes every boundary mask at that transition, not just a sampled set."
  }
]
