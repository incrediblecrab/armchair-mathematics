[
  {
    "idea": "Search the exceptional collision 3+7+11=21. The proposals (231,p) and (462,2p) are one search: their sums differ only by x ↦ −x. Start at p=257.",
    "why": "This targets a specific exception to the paper’s argument. The collision leaves only one exceptional coefficient in any alternative factor-reversal witness, making a sparse search possible even at large p.",
    "compute": "Set f=Φ_462+Φ_(2p), A=(1+x^21)(1+x^33)(1+x^77), and F=(1+x)Af. Search for monic W≠F of degree deg F with W(0)=2, W(1)=32 and WW*=FF*, where * denotes reversal. The coefficient norm forces exactly one positive-degree coefficient of W to be −1 or 2; all others are 0 or 1. Recover coefficient pairs from the ends using the lowest unmatched coefficient of FF*−WW*. For exhaustive coverage, the support-lag cutoff reduces the parameters to primes 257≤p≤5040 plus 5051 and 5059: candidate sites have forms (vp+c)/d with d∈{1,2,3} and |c|≤1260, so beyond 5040 no lag comparison changes within a prime residue class modulo 6.",
    "progress_signal": "A distinct W triggers exact factor extraction. Report p and a positive-degree factorization of f/gcd(f,x^(p−121)−1), not W alone. Exhausting the finite parameter set without a witness rules out both sign-equivalent families."
  },
  {
    "idea": "Merge the binary, trace-polynomial and prime-power proposals into (n,m)=(3pL,6pL), L=3^a p^b. Start with small lifts such as p=31, L=3, giving (279,558).",
    "why": "One low-degree calculation per prime covers every lift height. The residue classes modulo 24 change the cyclotomic stripping, not the underlying search. Defer the more expensive p-th-power test until the square and cube tests are settled.",
    "compute": "Let N(Y)=(1+Y)(1+Y^p)−Y^((p+1)/2). Strip every Φ_d from N by repeated exact division for d≤25; call the result H. This is exhaustive: a primitive conjugate within angular distance 4π/d of −1 gives |1+Y||1+Y^p|≤8π/d, whereas a zero requires that product to be 1. The original sum is 2N(x^(2L))/Φ_3(x^(2L)), so its stripped part is 2H(x^(2L)). Factor H, optionally factoring its half-degree trace polynomial first. For irreducible H with root α, test whether α is an r-th power in Q(α) for r=2, also r=3 if a>0, and r=p if b>0. These tests are exhaustive since 4∤2L.",
    "progress_signal": "A split of H lifts directly. A witness β^r=α gives the proper factor minpoly_Q(β)(x^(2L/r)); report it and the exact quotient for a specified pair. Negative power tests exclude every exponent with the same prime support."
  },
  {
    "idea": "Search the three-prime bases (n,m)=(15qL,30qL), L=3^a5^b, starting with q=7, L=3 and (315,630).",
    "why": "The first base polynomial has degree only 24. This merges the cubic-trace and mixed 3,5-lift proposals while retaining the fifth-power obstruction that a cubic-only search would miss.",
    "compute": "Extract E(Y) from E(x²)=(Φ_(15q)(x)+Φ_(15q)(−x))/2; deg E=4(q−1). Factor E over Q and remove all cyclotomic factors with multiplicity, leaving H. The exact stripped sum is 2H(x^(2L)). If H is irreducible, factor H(Y^r) separately for each prime r dividing 2L, rather than expanding the whole lift. Capelli’s criterion makes these separate tests exhaustive.",
    "progress_signal": "Two surviving factors counted with multiplicity already certify a split. Otherwise an exact identity H(Y^r)=UV with both degrees positive gives the certificate 2U(x^(2L/r))V(x^(2L/r)). H=1 gives only 2."
  },
  {
    "idea": "Search (p,2q) with odd primes p=q+2r, ord_r(2)=r−1 and r∤q+1. Begin with r=3, q=271 and (277,542), where the only candidate factor has degree four.",
    "why": "For fixed r the reconstruction cost depends mainly on r, not q. The sum has no cyclotomic factors, and the 2-adic block degrees plus the absence of real roots leave just one block to test for rationality.",
    "compute": "Write F=Φ_p+Φ_(2q) and N=(x²−1)F=x^q((x+1)x^(2r)+x−1)−2. Modulo 2 the candidate block is Φ_r², of degree d=2r−2. Hensel-lift it as a monic factor of N modulo 2^(2d+2) and center the coefficients to obtain G. This precision suffices because every root of N has modulus at most 3, bounding the coefficients of a monic degree-d divisor by 4^d. Compute N mod G exactly by modular powering.",
    "progress_signal": "Zero remainder gives F=G(F/G), since the candidate block is coprime to x²−1. A nonzero remainder excludes that parameter; a modular factor alone is not a hit."
  },
  {
    "idea": "Search the distinct equal-totient family (4p·2^a,6p·2^a), starting at p=127 with (508,762).",
    "why": "Only the base sum needs factoring. Its simple 2-adic root of valuation one prevents an irreducible non-cyclotomic remainder from splitting at any higher power-of-two lift.",
    "compute": "Set F=Φ_(4p)+Φ_(6p). Modulo p the quartic blocks are (x²+1)²−c(x²−x+1)² for nonzero nonsquares c. They are squarefree and their roots satisfy x^(p²)=x or x⁻¹. Thus strip by exact division for orders d dividing p²−1 or p²+1 with φ(d)≤2(p−1), then factor the quotient H over Q. Since F(0)=2 and F′(0)=1, its valuation-one root α belongs to H; if H is irreducible, X^(2^a)−α is Eisenstein over Q₂ for a>0.",
    "progress_signal": "Report F=C·U·V with C the verified cyclotomic product and U,V nonconstant. If H is irreducible, that single calculation excludes every a for the chosen p."
  },
  {
    "idea": "Test the four-prime base (1155k,2310k), k=3^a5^b7^c11^d, using only k∈{1,3,5,7,11}.",
    "why": "This gives five possible exponent-prime obstructions at one base. It ranks below the smaller bases because the even-part polynomial already has degree 240 and the largest individual lift test can reach degree 2640.",
    "compute": "Extract E(Y) from 2E(x²)=Φ_1155(x)+Φ_1155(−x). Factor E and strip cyclotomic factors with multiplicity to obtain G. For exact identification, a degree-s irreducible factor need only be compared with Φ_j for φ(j)=s and j≤2s². If G is irreducible, factor G(Y^r) separately for r=2,3,5,7,11. Since 4∤2k, no further obstruction appears at higher exponents.",
    "progress_signal": "The stripped sum is 2G(x^(2k)). A proper split G(Y^r)=UV certifies failure at k=1 for r=2 or k=r otherwise, by substituting Y=x^(2k/r). Five negative tests for irreducible G exclude the whole family."
  }
]
