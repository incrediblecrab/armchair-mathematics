[
  {
    "idea": "Search the (3p,6p) power towers first. Write n=3p·3^a p^b, m=2n, and L=2·3^a p^b. Start with (261,522) at p=29 and (363,726) at p=11.",
    "why": "One computation per prime covers the proposed residue classes and tower heights. At (261,522), an exact modular obstruction reduces the entire decision to one degree-48 factorization.",
    "compute": "Set A(y)=(1+y)(1+y^p)−y^((p+1)/2) and R=A/(Φ_3 Φ_12^ε), where ε=1 for p≡5 or 19 mod 24 and 0 otherwise. The sum is 2A(x^L)/Φ_3(x^L); its exact non-cyclotomic part is 2R(x^L). Factor R first. If it is irreducible, Capelli's criterion requires testing R(X^q) only for the distinct primes q dividing L, since 4 does not divide L. At p=29, R(4)=0 and R′(4)=3 modulo 7. This simple root is not a cube modulo 7, so an irreducible R cannot acquire a cubic split. Thus factoring R(X²) suffices for (261,522).",
    "progress_signal": "A split R(X^q)=UV gives the exact certificate 2U(x^(L/q))V(x^(L/q)), with both factors of positive degree. At p=29 an irreducible R(X²) instead excludes every (9·29·3^j,18·29·3^j), j≥0."
  },
  {
    "idea": "Test the (15p,30p) towers, starting with the cubic lift (315,630) at p=7.",
    "why": "The seed requires factoring a degree-24 base polynomial. The same base also tests fifth-power lifts, a possibility absent from the pure 3-power towers.",
    "compute": "For n=15pt, m=2n, t=3^a5^b, form E(y)=Σ_j [x^(2j)]Φ_(15p)(x)·y^j. The sum is 2E(x^(2t)). Factor E over Q and strip cyclotomic factors with full multiplicity to get R: a degree-d irreducible factor need only be compared with Φ_k for φ(k)=d and k≤2d². At the seed test R(X²) and R(X³); add R(X⁵) when b>0. These separate tests are exhaustive by Capelli and never exceed degree 20(p−1).",
    "progress_signal": "R=1 gives exactly 2. Otherwise a proper split R(X^q)=UV for q dividing 2t certifies the exact non-cyclotomic part 2U(x^(2t/q))V(x^(2t/q)). Negative tests exclude all heights with the same active primes."
  },
  {
    "idea": "Test the unequal-degree family (462,2p), beginning with (462,1006) at p=503.",
    "why": "The collision 3+7+11=21 puts this family in the stated theorem exception. The seed is particularly clean: its degree-502 sum has no cyclotomic factor, so any proper rational split counts.",
    "compute": "Put f=Φ_462+Φ_(2p). From f*−f=(x^(p−121)−1)Φ_462, where * denotes reversal, its full cyclotomic part is gcd(f,x^(p−121)−1). At p=503 the possible orders divide 382. Neither 1 nor −1 is a zero; orders 191 and 382 are excluded because (1+x)f reduces modulo x^382−1 to the nonzero degree-121 polynomial (1+x)Φ_462+1+x^121, whereas both cyclotomics have degree 190. Factor f directly at this seed. For a family-wide search, set F=(1+x)(1+x^21)(1+x^33)(1+x^77)f and match coefficient-weighted exponent differences for a monic W≠F with WW*=FF*, W(0)=2 and W(1)=32.",
    "progress_signal": "For an autocorrelation hit, set R=f/gcd(f,x^(p−121)−1) and G=gcd(R,W). Report p and the exact product R=G(R/G) with both degrees positive. The coefficient collision alone is not a hit."
  },
  {
    "idea": "Search the (5q,10q) towers, starting with (505,1010) at q=101.",
    "why": "This gives a different two-prime core with an explicit degree-200 base at the seed. The expensive qth-power test can be deferred until the base, square and fifth-power tests are settled.",
    "compute": "For t=5^a q^b, n=5qt and m=2n, form E(y)=[(1+y^q+y^(2q))(1+y+y²)−y^((q+1)/2)(1+y^q)(1+y)]/Φ_5(y). Strip all cyclotomic factors of E with multiplicity to get R. The exact residual is 2R(x^(2t)). If R is irreducible, test whether its root α in Q(α) is a square, a fifth power if a>0, or a qth power if b>0, by exact binomial factorization over that field.",
    "progress_signal": "A base split lifts immediately. A witness β^s=α gives the proper rational factor Norm(x^(2t/s)−β); verify it by division into R(x^(2t)) and retain the positive-degree quotient. No test depends on the magnitudes of a and b."
  },
  {
    "idea": "Test balanced odd squarefree cores (ND,2ND), beginning with N=715=5·11·13 and D=1.",
    "why": "For an odd number of prime factors with p_max+1<p_1+p_2, a large coefficient survives taking the even part. At N=715 it is −4 in the sum at degree 14D. This distinguishes the search from the smaller cores, but coefficient height is only a selection heuristic.",
    "compute": "Let D have prime support contained in N. Form E_N(y)=Σ_j [x^(2j)]Φ_N(x)·y^j and strip its cyclotomic factors with multiplicity to obtain R. The non-cyclotomic part is 2R(x^(2D)). For N=715 the base degree is 240. Test the base and square lift first; test R(X^q) for q=5,11,13 only when q divides D. The largest decision degree is 3120, independent of the exponents in D.",
    "progress_signal": "A positive-degree split R(X^q)=UV certifies 2U(x^(2D/q))V(x^(2D/q)) for every D with q dividing 2D. If R is nonconstant and every active prime test is irreducible, Capelli excludes all those lifts."
  },
  {
    "idea": "Search (p,3p) through sparse autocorrelation, starting with p=503 and the pair (503,1509).",
    "why": "The sum S=Φ_p+Φ_(3p) has no cyclotomic factors: a root of unity would have order dividing p−1 by reversal, and evaluating there gives no zero. Direct factorization has degree 1004 at the seed, but the alternative search needs at most seven unknown interior exponents regardless of p.",
    "compute": "Set N=(x³−1)S=x^(2p+1)−x^(2p)+x^(p+2)+2x^(p+1)−x²−2. Seek a monic W≠N of the same degree with W(0)=−2 and WW*=NN*. The interior squared coefficients must sum to 7: either seven entries ±1, or one ±2 and three ±1. Branch on signs and coincidences of exponent differences, equating their weighted counts by exact integer linear feasibility. This tests whether a nonreciprocal unit-constant factor can be reversed.",
    "progress_signal": "For a feasible prime p, compute G=gcd(S,W) and exhibit S=G(S/G) with both degrees positive. Infeasibility excludes the tested parameters; none of the proposed seeds is itself a certified counterexample."
  }
]
