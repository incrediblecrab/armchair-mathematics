[
  {
    "idea": "Certify the sharp uniform cubic bound L ≤ 3/2 first, and retire the duplicate cubic seed searches.",
    "why": "The odd lift g(t,x)=t f(tx) preserves degree at most three and all original singleton coefficients. Orienting t makes its singleton coefficient nonnegative. Thus an odd-cubic bound covers arbitrary Boolean cubics at uniform bias, but does not exclude biased amplification.",
    "compute": "For an odd cubic with L>3/2, quarter-integrality gives W₁≥L/4>3/8. Total influence is 3−2W₁<9/4, and each relevant derivative has support density at least 1/4, so at most eight coordinates matter. Pad to nine. On the 36 inputs with two minus signs, each singleton character sums to 20 and each triple character sums to zero. Hence the shell sum is 20L: it is even and a multiple of five, so it is at most 30.",
    "progress_signal": "A Lean lemma L≤3/2, sharp for three-bit majority, would replace the proposed cubic truth-table, derivative-spectrum, switch-bit, and independence-design searches. It would not prove P."
  },
  {
    "idea": "Search the odd 12-bit quintic seed, reducing both proposed shell cases to one sparse incidence problem.",
    "why": "The shell identity 1440L=65f(+)+8A₃+3A₄, where Aⱼ is the shell sum, and sixteenth-integrality leave only L=9/4 above √5. This forces f(+)=1 and negative shell counts (b₃,b₄)=(1,9) or (4,1). A witness amplifies because (9/4)²>5.",
    "compute": "First check the 11-bit identity 80L=A₃+5f(+) on characters of sizes 1,3,5; their three-minus shell sums are 75,−5,−5. Average the 12-bit gate over coordinate i and apply this identity. Since 80(L−f̂({i})) is a multiple of five, the number of negative triples omitting i plus negative quadruples containing i is 0 mod 5. This kills (4,1): every coordinate outside the unique quadruple would have to belong to all four triples. In (1,9), each of the nine coordinates outside the unique triple must occur in at least four negative quadruples. There are exactly 36 incidences, so each occurs four times and none lies in the triple. Fix that triple, then solve the remaining level-7,9,11 Walsh equations. Try the order-three orbit restriction first.",
    "progress_signal": "A table with total unnormalized singleton sum 9216 and zero high Walsh sums gives a seed for answer_notP. The same 11-bit identity gives L≤170/80<√5 outright, so neither the stopped 11-bit tree nor the lifted five-plus-five search needs a solver."
  },
  {
    "idea": "Test six-bit cubics preserving bias 1/4 using absolute, not signed, coordinate derivatives.",
    "why": "This is a 64-bit feasibility problem that the uniform cubic cutoff does not settle. Absolute derivatives multiply along disjoint tree paths; flipping individual fair input bits at the leaves converts their absolute singleton mass into the signed sum required by P.",
    "compute": "For table bits g_T impose Σ_T 3^(6−|T|)g_T=1024 and zero Möbius coefficients above degree three. Set Bᵢ=Σ_{T not containing i}3^(5−|T|)(g_{T∪{i}}−g_T). Test Σᵢ εᵢBᵢ≥1774 for seven sign patterns, one per possible number of negative signs.",
    "progress_signal": "A feasible table, seeded with disjoint two-bit ANDs, gives absolute singleton mass (Σᵢ|Bᵢ|/1024)^k at degree at most 2·3^k. Seven certified misses exclude this specific bias and arity."
  },
  {
    "idea": "Run a shared exact bias-polynomial sieve for single cubic and quartic gates, then for pairs of six-input cubics.",
    "why": "Layer counts and endpoint data are much cheaper to enumerate than truth tables. The same amplification argument handles irrational fixed points without lexicographic seeds or a Gaussian limit: leave each leaf free with probability a=2min(p,1−p), otherwise freeze it to the more likely bit. At a fixed point of the tree response R, the expected restricted singleton sum is a·R′(p)^k, with no degree increase.",
    "compute": "For single cubics pad to 12 inputs and enumerate the first four layer counts; for quartics pad to nine and enumerate the first four counts and the output at all ones. Recover the polynomial B and reject invalid remaining counts. Isolate interior roots of B(p)=p and test B′(p)²>d. For two six-input cubics, each candidate B is determined by its endpoint bits and two endpoint neighbor counts: at most 196 profiles. Test R=B₁∘B₂ for R(p)=p and R′(p)²>9. Realize only surviving profiles, using individual high-degree Möbius constraints.",
    "progress_signal": "Realizing tables and a certified root interval give a route to answer_notP by taking even depths and choosing a restriction at least as good as the expectation. A polynomial survivor alone is not a Boolean witness."
  },
  {
    "idea": "Lift the explicit 13-bit quintic profile using blocks of sizes (3,3,3,4).",
    "why": "The profile already has bias polynomial (9t−14t³+9t⁵)/4 in the input sign mean t. Its singleton sum is therefore 9/4; the remaining issue is individual high-degree coefficients, not the objective.",
    "compute": "Use 160 antipodally paired block-weight variables. For weights 0 through 6 impose negative counts (0,3,12,10,10,171,624), weighting each orbit by its product of binomial coefficients. Impose zero Walsh sum for one representative of every block-intersection vector of odd total size at least seven.",
    "progress_signal": "A satisfying orbit table is an exact balanced seed. Infeasibility excludes this symmetry class for the specified profile, not all 13-bit lifts."
  },
  {
    "idea": "Screen all balanced quartic seeds by integer Hamming-layer profiles before attempting truth-table lifts.",
    "why": "This covers every arity for the uniform balanced quartic strategy. A qualifying seed has L≥17/8 and W₁≥L/8. Each relevant bit has influence at least 1/8, while total influence is at most 4−3W₁, leaving at most 25 relevant bits.",
    "compute": "For m≤25 let aⱼ=2hⱼ−binom(m,j), where hⱼ counts positive outputs. Require Σaⱼ=0, 8Σ(m−2j)aⱼ≥17·2^m, and zero coefficients above degree four in Σaⱼ(1−z)^j(1+z)^(m−j). Attempt individual Walsh constraints first at the smallest surviving m.",
    "progress_signal": "Infeasibility of every profile would exclude all balanced quartic seeds with L>2. Only a Boolean lift, not a feasible profile, gives the amplifying witness."
  },
  {
    "idea": "Test the positive-query charge recurrence as a distinct route to answer_P.",
    "why": "If R is the minimum expected number of queries having positive current singleton coefficient, stopping when L≤0, the splitting identity and martingale variance bound give max(L,0)²≤R·Var(f). Thus a dimension-independent bound R≤K·deg(f) would suffice.",
    "compute": "Join pairs of four-bit degree-at-most-three tables with identical cubic coefficients to obtain exactly the five-bit cubics. Memoize R=0 for L≤0 and otherwise minimize 1[aᵢ>0]+(R₊+R₋)/2 over query coordinates. Compute the maximum R/deg on nonconstant tables in dyadic arithmetic.",
    "progress_signal": "An extremizer tests the sharp candidate K=1 and gives concrete restrictions to inspect for an induction. A value above one refutes only that constant for the charge method; a finite maximum below it is not a proof of P."
  },
  {
    "idea": "Test degree-five gates with fixed bias 3/8, filtering the bias polynomial before solving the cyclic table.",
    "why": "The bottom gate x₁ AND (x₂ OR x₃) reaches bias 3/8 exactly with uniform slope 5/4. A fixed-point slope of magnitude greater than √5 would therefore amplify without any approximation or random restriction.",
    "compute": "For the integer acceptance polynomial B, the rational root forces 8p−3 to divide B(p)−p in ℤ[p]. Evaluating at 0 and 1 forces B(0)=0 and B(1)=1, so write B(p)−p=p(1−p)(8p−3)H(p) with deg H≤2. Filter by valid layer counts and B′(3/8)²>5, then impose the surviving counts and degree constraints on the 432 truth-table orbits under rotation of the first ten of twelve bits.",
    "progress_signal": "A realizing orbit table gives slope (5/4)B′(3/8)^k at degree at most 3·5^k. A miss at the orbit stage excludes only the specified symmetry."
  },
  {
    "idea": "Use block-weight finite differences for the higher-degree searches: five triples at degree seven, then blocks (6,7,8) at degree nine.",
    "why": "Both are exact Boolean orbit-table searches for a balanced gate whose singleton sum exceeds √d. Majority gives an explicit starting score above the threshold; unlike a threshold representation, the finite differences test the actual Fourier degree.",
    "compute": "For block sizes m and antipodal signs yᵤ, impose Δʳy(0)=0 for every |r|>d. Compute T=Σᵤ yᵤ(n−2|u|)∏ⱼbinom(mⱼ,uⱼ). Test T>0 and T²>d·2^(2n). The five-triple case has 512 independent signs; prioritize assignments by their exact score loss from majority. The 21-bit case has 252 antipodal pairs and can be narrowed by the proposed odd cubic separator.",
    "progress_signal": "A winning sign table can be checked using integers alone before formalizing block composition. If the separator is imposed, infeasibility excludes only tables admitting that separator."
  }
]
