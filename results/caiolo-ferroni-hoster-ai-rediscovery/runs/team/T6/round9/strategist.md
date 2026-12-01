[
  {
    "id": "H1",
    "idea": "Test unions of exact fibres of a quadratic pencil in PG(5,5), allowing its common zero locus to be kept or deleted independently.",
    "why": "For u,v in F₅³, put A=u·u and B=v·v. The value [A:B] distinguishes points that the square classes of A and A+B merge: (A,B)=(1,0) and (1,3) give two squares in both cases. Removing one fibre can therefore destroy a spanned line or plane that the square-class masks cannot remove separately.",
    "compute": "Test all 127 nonempty unions of the six [A:B] fibres and the base locus A=B=0. As matched controls, test the 511 nonempty square-class masks of (A,A+B). Both scans can use one O(3,5)×O(3,5) orbit table: split each fibre by the square class of its first nonzero coordinate in (A,B). Keep an ambient subspace U only if its selected points span U; use all-rank containment counts between retained orbits and Theorem 4.9 to obtain Γ=a+bt+ct² for rank-six masks.",
    "progress_signal": "A mask with b²<4ac certifies failure, with exact H*(x)=a(1+x)⁵+bx(1+x)³+cx²(1+x). Short of that, compare the exact maximum of 4ac/b² for fibre masks unavailable to the square-class scan against the best square-class mask at the same field size. The evidence so far favors the conjecture."
  },
  {
    "id": "H2",
    "idea": "Search asymmetric matroid free products P□Q of projective geometries over different field sizes, testing both factor orders.",
    "why": "For P of rank a, the free product has rank R(A,B)=min(a+r_Q(B),r_P(A)+|B|). Before a flag contains all of P, it can use dependent subsets of Q as if they were independent; afterward it can use only Q-flats. Reversing the factors changes where this transition occurs without changing total rank. This is absent in a direct sum or a marked 2-sum.",
    "compute": "Take P=PG(a−1,q), Q=PG(b−1,s), with a,b in {3,4,5} and q,s in {2,3,5,8,16,64}. Use Propositions 4.6–4.7 without enumerating points. The flats are (E_P,B) for B a Q-flat, and (A,T) for A a proper P-flat with |T|−r_Q(T)<a−r_P(A). Below the latter the interval is [0,A]×Boolean(|T|). Inside each Q-flat, count subsets T by size and span dimension using Gaussian binomials and Möbius inversion. Compute Γ exactly and Sturm-count its square-free part.",
    "progress_signal": "A negative-root count below the square-free degree, together with the ordered parameter tuple and H*(x)=(1+x)^(a+b−1)Γ(x/(1+x)²), is a counterexample. A useful exclusion is an all-field certificate for the (3,3) case: derive its quadratic discriminant symbolically and test whether shifting q=2+u, s=2+v gives nonnegative coefficients and positive constant."
  },
  {
    "id": "H3",
    "idea": "Compare two rank-seven transversal matroids with identical class sizes but different three-class matching constraints.",
    "why": "Use the seven Fano points as matching slots; each element supported on a Fano line can match any of its three points. Put m≥3 elements on each of three distinguished lines and n on each other line. Every distinguished pair has rank five. But three concurrent distinguished lines span rank seven, whereas three forming a triangle span rank six and hence lie in a hyperplane. This isolates a change in triple incidence invisible to every pairwise rank comparison.",
    "compute": "For each pattern and n in {1,2,3,6}, compute Γ at m=3,…,9. For class counts c_L use the matching rank min_U(|U|+Σ_{L not contained in U}c_L), over the 128 slot subsets U. Test flatness by single-element additions and count nested flats with binomial multiplicities. Interpolate each cubic Γ coefficient in m with degree at most six: along any flag each distinguished class has at most two individually chosen elements before the whole class enters, since any three span it.",
    "progress_signal": "Isolate the real roots of the resulting discriminant polynomial in m and test its negative intervals for integers m≥3. A negative cubic discriminant at such an integer, with the line pattern, n and exact H*(x)=(1+x)⁶Γ(x/(1+x)²), certifies failure. If none occurs, checking degree drops separately gives an all-m exclusion for both incidence patterns at the tested n, not just a finite grid."
  }
]
