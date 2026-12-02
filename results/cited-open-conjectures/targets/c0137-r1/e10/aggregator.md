[
  {
    "idea": "Test (973,1251)=(7·139,9·139) for a repeated factor over Q, then apply the same sieve to (35p,39p).",
    "why": "This is the cheapest target with a specific positive signal. For the traces A=t³+t²−2t−1 and B=t³−3t+1, disc_t(A−yB) has remainder 139(1+8y) modulo y²+5. Since −5 is nonsquare modulo 139, this gives a repeated root modulo 139, not merely a modular factor.",
    "compute": "Set S=Φ₉₇₃+Φ₁₂₅₁. First try gcd(S,S′) at another odd prime: a constant gcd rules out repetition over Q. Otherwise compute the gcd over Q and factor it. For (35p,39p), use the degree-12 traces A,B of Φ₃₅,Φ₃₉; put Δ(y)=disc_t(A−yB). Screen primes 13<p≤997 by gcd(Δ(y),Δ(−y),y^(p−1)+1) modulo p before computing rational gcds.",
    "progress_signal": "A noncyclotomic irreducible D and the exact quotient S/D² certify a counterexample. A constant rational gcd excludes only repeated factors."
  },
  {
    "idea": "Test whether squaring the variable splits the stripped even part for (pq,2pq), starting with (505,1010), (697,1394), and (1073,2146).",
    "why": "One trace-field test covers the 5q proposals and the overlapping prime congruence classes. It is exhaustive for each specialization, unlike a search for a prescribed divisor. These are not the 3q or 15q lift families addressed in the log.",
    "compute": "Extract E(Y)=Σᵢ[x^(2i)]Φ_pq(x)·Yⁱ and strip its cyclotomics with multiplicity to get H. The requested part is exactly 2H(x²). Factor H first. If H is nonconstant and irreducible, cheaply reject a square-induced split unless H(x²)≡H(x)H(−x) mod 4: any monic factorization B(x)B(−x) forces B≡H mod 2. For survivors write H(Y)=YᵈT(Y+1/Y) and test s²=t+2ε in Q[t]/(T) for ε=±1.",
    "progress_signal": "A split of H already suffices. A square witness gives the exact identity H(x²)=Norm(x²+ε+sx)·Norm(x²+ε−sx). Both factors have positive degree and neither has a root of unity."
  },
  {
    "idea": "Factor actual (33p,35q) specializations, prioritizing the fixed-gap branch (p,q)=(48k+23,40k+19), then the twin-prime branch q=p+2.",
    "why": "The fixed-gap branch has a known stripped polynomial and unusually restrictive divisor endpoints. The twin branch adds a second exponent collision. Neither requires inferring a univariate factorization from a bivariate one.",
    "compute": "Start with k=1, giving (2343,2065). For simultaneous primes in the fixed-gap branch, the totient gap is 8 and gcd(S,x⁸−1)=x⁴+1. Set R=S/(x⁴+1). Any split has a proper monic divisor D with D(0)=D(1)=D(−1)=1: R has constant 2, takes value 1 at both endpoints, and has no real roots. Filter modular factor products by these three equalities before lifting. For the twin branch start with p=41,q=43, giving (1353,1505); use R=S/gcd(S,x^(4p+44)−1).",
    "progress_signal": "An exact proper division R=DQ certifies two noncyclotomic factors. Incompatible modular divisor degrees can instead exclude a specialization without lifting."
  },
  {
    "idea": "Search primitive equal-totient sums for prescribed monic factors, using exact remainders rather than factoring the sums.",
    "why": "For distinct odd indices of equal totient, S has leading coefficient 2 but is primitive: its summands have distinct root orders modulo 2. Consequently a monic divisor containing a noncyclotomic factor forces a second one in its cofactor.",
    "compute": "For (n,m)=(15(3t+1),35(t+1)), scan 12≤t≤10000 with both linear forms prime. Test L(−x²), where L(y)=y¹⁰+y⁹−y⁷−y⁶−y⁵−y⁴−y³+y+1; first sieve by the necessary condition L(−y) | Φ_n(y)−Φ_m(y). For (n,m)=(3p,7q), p=3q−2 and 7<q≤10000 both prime, test D(xᴸ), D=x¹²−x⁸+x⁶−x⁴+1, L=3ᵃ7ᵇ, 12L<6(q−1). Skip 3∤L: at a primitive sixth root ζ, D(ζᴸ)=4 but S(ζ)=2. Compute surviving remainders exactly.",
    "progress_signal": "Return the indices, monic divisor, and exact quotient; strip cyclotomics from both sides. A zero modular remainder alone does not count."
  },
  {
    "idea": "Test fresh-prime transfer between even and odd coefficients for (5sr,10sr), starting with (715,1430) from s=11,r=13.",
    "why": "Two gcds in the smaller parent polynomials can detect distinct factors of the larger sum. Adjoining r does not repeat a power lift excluded by the log.",
    "compute": "For primes 11≤s<r≤101 put a=5s and write Φₐ(x)=E(x²)+xO(x²). Strip cyclotomics from E,O to obtain E₀,O₀. Compute U=gcd(E₀(Y),O₀(Yʳ)) and V=gcd(O₀(Y),E₀(Yʳ)) by powering modulo the first argument. The transfer identity is Φₐ(Y)Eₐᵣ(Y)=E(Y)E(Yʳ)−Y^((r+1)/2)O(Y)O(Yʳ), where Eₐᵣ is the even extraction of Φₐᵣ.",
    "progress_signal": "If U and V are nonconstant, verify U(x²)V(x²) divides the original sum. They are coprime and cyclotomic-free. A single hit needs a nonconstant stripped cofactor."
  },
  {
    "idea": "Exploit the two collisions at (2967,1187), where no cyclotomic stripping is needed.",
    "why": "Every proper rational factor here would count. The totient gap is 662=2·331, so the only possible cyclotomic orders are 1,2,331,662. The values S(1)=1188 and S(−1)=2 exclude all four.",
    "compute": "Try exact factorization of the degree-1848 S first. For a structured alternative use F=(1+x¹¹⁸⁷)(1+x⁶⁹)(1+x¹²⁹)(1+x⁹⁸⁹)+(1+x³)(1+x²³)(1+x⁴³)(1+x²⁹⁶⁷), a multiple of S(−x). Enumerate monic H with H(0)=2, H(1)=32 and HH*=FF*, where * denotes reversal. The coefficient square-sum 38 permits exactly two coefficients outside {0,1} beyond the constant, each −1 or 2. Match autocorrelations inward and compute gcd(H,S(−x)) for completed alternatives.",
    "progress_signal": "Return an exact factorization S=DQ with 0<deg D<1848. A second autocorrelation mate without a proper gcd is not a certificate."
  },
  {
    "idea": "Use one reversal search for the equal-prime-sum collision families, including (1047,1735), (1059,2443), and (2419,2491).",
    "why": "The twin-prime, gap-four, and four-prime-progression proposals share the same mechanism. Writing n=ab and m=cd, the collision a+b=c+d leaves only one exceptional nonconstant coefficient to enumerate. This is more expensive than a gcd screen but does not guess a divisor degree.",
    "compute": "Use (a,b;c,d)=(3,349;5,347), (3,353;7,349), and (41,59;47,53). Set F=(1+xⁿ)(1+xᶜ)(1+xᵈ)+(1+xᵐ)(1+xᵃ)(1+xᵇ) and R=S/gcd(S,x^|φ(n)−φ(m)|−1). Enumerate monic H with H(0)=2, H(1)=16 and HH*=FF*. The coefficient square-sum 20 allows exactly one −1 or 2 beyond the constant; all other coefficients are binary. For each completed H≠F take gcd(R,H(−x)).",
    "progress_signal": "Only a proper positive-degree gcd and its exact quotient in R certify a split. Forced collisions and surviving prefixes do not change the log’s verdict."
  }
]
