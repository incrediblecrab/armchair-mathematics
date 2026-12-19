[
  {
    "idea": "Look for a factorization valid for every new prime r in a shared-prime family (ar,br), before testing individual sums.",
    "why": "For r not dividing ab, Lemma 3.4 gives Φ_a(x)Φ_b(x)(Φ_ar(x)+Φ_br(x)) = K(x,x^r), where K(X,Y)=Φ_a(Y)Φ_b(X)+Φ_b(Y)Φ_a(X). A factorization of K over Q can expose two factors whose degrees both grow with r; neither would appear in a bounded divisor catalogue.",
    "compute": "Take distinct odd squarefree composite a,b≤65 with unequal totients, starting with (15,35). Factor K over Q[X,Y]. For each split kernel, specialize at the first three primes r not dividing ab with max(ar,br)>500; (a,b,r)=(15,35,37) gives (555,1295). Form the original sum S directly. With D=|φ(ar)−φ(br)|, compute R=S/gcd(S,x^D−1), using Lemma 3.1.",
    "progress_signal": "For a specialized kernel factor A, the exact inequality 0<deg gcd(R,A(x,x^r))<deg R gives a certificate: output that gcd and its quotient in R. An irreducible kernel rules out only this uniform factorization, not an exceptional specialization."
  },
  {
    "idea": "Search for a repeated non-cyclotomic factor where one summand is the dyadic binomial Φ_(2N)=x^N+1.",
    "why": "A repeated factor alone suffices. For S=x^N+1+Φ_m, the identity NS−xS′=N(1+Φ_m)−xΦ′_m eliminates the high power. Since S(0)=2, the gcd of S with this lower-degree polynomial is exactly gcd(S,S′) up to normalization. When N≠φ(m), Lemma 3.1 rules out repeated cyclotomic factors.",
    "compute": "Test N=2^k for 9≤k≤15 and odd squarefree m≤1001 with at least three prime factors and φ(m)≠N; start at (2N,m)=(1024,231). Set H=N(1+Φ_m)−xΦ′_m. At small odd primes not dividing N−φ(m), compute x^N mod H by repeated squaring and test gcd(S mod H,H). A unit gcd at one prime excludes the pair. For survivors compute the gcd over Q.",
    "progress_signal": "A nonconstant rational gcd is decisive, not merely a candidate. Extract an irreducible factor h of it, compute R=S/gcd(S,x^|N−φ(m)|−1), and exhibit the exact division h² | R. Modular gcds of positive degree alone do not count."
  },
  {
    "idea": "In equal-degree pairs (8s,p) with p=4φ(s)+1 prime, look for a primitive nonmonic factor with all roots on the unit circle alongside a factor with a root off it.",
    "why": "For odd squarefree s>1, write S=Φ_(8s)+Φ_p=x^d T(x+1/x), where 2d=p−1. The top two coefficients of T are 2 and 1: Φ_(8s) has zero next-to-leading coefficient, while Φ_p has coefficient 1. Thus T is primitive and its reversed polynomial has a unique even 2-adic root. This singles out the nonmonic trace factor without guessing a divisor of S. Unlike a monic factor, a primitive nonmonic factor need not be cyclotomic even if all its roots lie on the unit circle.",
    "compute": "Use odd squarefree 65≤s≤200 with p prime, starting at s=85, hence (680,257). Hensel-lift the even root u of Y^d T(1/Y) modulo 2^256. For 1≤k≤8 search bounded integer relations u^k H(1/u)=0 modulo 2^256 for primitive H of degree k and leading coefficient 2. If all roots of H lie in [−2,2], its coefficient of t^(k−j) has absolute value at most 2·binom(k,j)·2^j. Test exact divisibility H | T before doing any root counts.",
    "progress_signal": "Use Sturm counts to certify that H has all roots in [−2,2] and T/H has a nonreal root. Then x^k H(x+1/x) is primitive with leading coefficient 2, so it cannot consist solely of cyclotomic factors; the nonreal trace independently certifies a non-cyclotomic factor in the quotient. Strip all Φ_j with φ(j)≤deg S by exact division with multiplicity and output the two surviving factors."
  }
]
