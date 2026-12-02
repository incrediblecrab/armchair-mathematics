[
  {
    "idea": "Look for a split in the trace polynomial of Φ_{3p}+Φ_{5q}, with q and p=2q−1 both prime. Start at (n,m)=(831,695), corresponding to q=139.",
    "why": "Both summands have degree 4(q−1), but their indices are coprime and are not sign twins. This is the equal-totient exception in Theorem 7.1: Lemma 3.1 does not force reciprocal factors to be cyclotomic. A split can therefore occur in the trace polynomial itself, without any power substitution.",
    "compute": "For 89≤q≤251 satisfying the primality conditions, set d=2(q−1) and write the sum as x^d T(x+1/x). Factor T over Q. A primitive irreducible trace factor h with positive leading coefficient has cyclotomic pullback exactly when h is monic and all its roots lie in [−2,2]; test this by an exact Sturm count.",
    "progress_signal": "Two surviving trace factors, counted with multiplicity, give a certificate: output their pullbacks x^deg(h) h(x+1/x) and the exact cyclotomic factors removed from the original sum. At most one survivor rules out this particular splitting mechanism for that pair."
  },
  {
    "idea": "Search backward from a small nonreciprocal unit factor, starting with D=x^4−x+1, rather than factoring individual sums.",
    "why": "For unequal totients the sum is monic with constant 2. If D divides it, then even after every cyclotomic factor is stripped, the cofactor of D is monic with constant ±2 and cannot be cyclotomic. Thus one exact divisibility test can certify both required factors.",
    "compute": "Take coprime odd squarefree n,m≤50000 with respectively three and two prime divisors, unequal totients, and max(n,m)>500. Test the irreducible nonreciprocal templates D=x^d±x^j+1 with d even, 4≤d≤12, and j odd, 0<j<d. For each D choose two primes with roots a of D of multiplicative order >50000. At each root compute Φ_k(a)=∏_{e|k}(a^e−1)^μ(k/e) modulo its prime. Hash the two residues for n and match against their negatives for m; perform exact division only on matches.",
    "progress_signal": "For an exact hit, output n,m,D and the identity Φ_n+Φ_m=C·D·H, where C=gcd(Φ_n+Φ_m,x^|φ(n)−φ(m)|−1) is the entire cyclotomic part by Lemma 3.1. No residue matches excludes the tested templates throughout the specified range; a modular match alone proves nothing."
  },
  {
    "idea": "Target a repeated noncyclotomic factor of Φ_p+Φ_m by selecting exceptional primes p from a resultant. Use m∈{15,21,33,35,55,77} and 503≤p≤20000.",
    "why": "Set A(x)=1−(x−1)Φ_m(x), so (x−1)(Φ_p+Φ_m)=x^p−A(x). A repeated monic factor gives a root a modulo p with A′(a)=0 and A(a)=a^p. Hence A′(A(a))=A′(a)^p=0: a critical point must map to another critical point. This restricts p before the degree-p polynomial is built.",
    "compute": "For each m compute R=Res_x(A′(x),A′(A(x))). Test only primes dividing R; if R=0, retain the whole bounded range. Screen them by gcd(A′,x^p−A) over F_p, computing x^p modulo A′. For survivors compute gcd(x^p−A,xA′−pA) over Q; the second argument has degree at most φ(m)+1.",
    "progress_signal": "A positive-degree irreducible factor h of the rational gcd gives the certificate h² dividing the stripped sum: x=1 is simple in x^p−A, and Lemma 3.1 makes every cyclotomic divisor of the sum simple. Output p,m,h and the exact quotient after stripping and dividing by h². A nonzero R also excludes this mechanism for every prime p>500 not dividing R, even beyond the scan."
  }
]
