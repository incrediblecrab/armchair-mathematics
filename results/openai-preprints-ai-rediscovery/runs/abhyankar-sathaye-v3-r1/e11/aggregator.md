[
  {
    "idea": "Repair a quadratic leading relation by an ambient locally nilpotent shear.",
    "why": "Highest promise: directly attacks the missing terminating ambient repair rather than changing target coordinates. The pilot is inexpensive; extending cancellation beyond it is the substantive open step.",
    "compute": "For Δ=ZX+Y², verify that Y'=Y−Zh and X'=X+2Yh−Zh² define an automorphism when h∈ℂ[Z,Δ]. Test ρ(X,Y,Z)=(−2t³−st⁴,t+st²,s) with h=Δ, obtaining (0,t,s). Prove that cancelling the leading residue of Y strictly lowers the residue degree of X as well.",
    "progress_signal": "A verified degree-decreasing repair, followed by another presentation where the required h can be found by subalgebra membership."
  },
  {
    "idea": "Use generic-curve units to identify repeated mixed factors removable from quotient lifts.",
    "why": "Targets the mixed and repeated centers left unresolved by scalar repair. The explicit example is cheap; the general unit-group lemma costs more and does not guarantee a coordinate in the contraction.",
    "compute": "Take F=z, b(s)=x, b(t)=x²+y(1+zy²)², D=1+zy² and h=t−s². Verify that the generic section ring is K[D,D⁻¹], with y=h/D² and z=(D−1)D⁴/h². Dividing b(h) by D² recovers y. Then prove the proposed unit-group description using unique factorization and scalar residues.",
    "progress_signal": "A certified repeated-factor repair on a nonbirational chart, plus a precise criterion identifying further removable factors."
  },
  {
    "idea": "Separate birational lift selection from denominator repair using bounded Padé reconstruction.",
    "why": "A relatively low-cost diagnostic for a documented obstruction: some chosen lifts admit no rational inverse. Exact substitution can certify successful reconstructions before formalizing the general degree bound.",
    "compute": "For T=z, U=y and V=(1+aT)x+cTx², reconstruct x(T) through order 12 using numerator and denominator degrees at most three and Q(0)=1. Verify reconstructed identities exactly. Establish that reconstruction succeeds precisely when c=0. Subsequently justify the general Bézout bound B(B deg F+1).",
    "progress_signal": "An exact rational inverse or a certified bounded-reconstruction failure, clearly distinguished from an inconclusive short jet computation."
  },
  {
    "idea": "Use residues to rule out retaining a particular quotient lift during completion.",
    "why": "Low-cost, targeted diagnosis of when both original lifts must change. This does not obstruct F itself and avoids repeating scalar-only repair attempts.",
    "compute": "In the cusp chart, set a=1−t, L=ay+tx, u=x(a+tL), v=L(a+tu). Verify that the relative differentials for fixed u and fixed v are respectively dL/[a(a+tL)] and dL/[atL(a+tL)], with nonzero residues. After the mixed division recovering L, verify that the differential becomes −dx/a and is exact.",
    "progress_signal": "A rigorous obstruction to every polynomial mate retaining either original lift, and its disappearance after a specific mixed repair."
  },
  {
    "idea": "Study the local-slice ideal of a Jacobian derivation on a generic affine-line fiber.",
    "why": "Offers a conditional route to repairing one lift without first completing the chart. The first algebraic lemma is manageable; proving the ideal is the unit ideal remains an explicit missing step.",
    "compute": "Assume the generic (F,U)-fiber is an affine line and D=Jac(F,U,−) reduces to c∂/∂V. Prove local nilpotence and that I={Ds mod F : D²s=0} is a nonzero ideal of ℂ[Ū]. When F divides Ds, replace s by (s−h(U))/F and use degree descent. Prove I=(1) exactly characterizes a local slice with the prescribed residue V.",
    "progress_signal": "A formal nonvanishing theorem for I and a computable obstruction or construction for I=(1), without asserting this universally."
  },
  {
    "idea": "Extend divergence obstructions from exposed vertices to entire Newton faces.",
    "why": "Stronger than ordinary point counting and closely aligned with the verified characteristic-p coefficient lemmas. Coefficient checks are inexpensive; the Jacobian-residue and specialization bridges require additional formalization.",
    "compute": "Prove that the quotient hypothesis yields HF^(p−1) as a polynomial divergence after suitable good reduction. Test F=x²y²+z⁴+G, deg G<4, with H=z: the coefficient at (p−1,p−1,2p−1) is binomial(p−1,(p−1)/2), nonzero for odd p. Also test the sextic face x⁴y²+y⁴z²+z⁴x² with H=xyz and p≡1 mod 3.",
    "progress_signal": "A characteristic-p contradiction for a face whose vertices omit variables, followed by a justified characteristic-zero exclusion."
  },
  {
    "idea": "Merge weighted-face point counts and exchange power sums into one finite-field coefficient test.",
    "why": "Consolidates the duplicate counting proposals. Arithmetic pilots are cheap, but a characteristic-zero conclusion needs specialization of a hypothetical certificate and persistence across good characteristics.",
    "compute": "Derive the coefficient formula for zero counts. Use F=x³y+y²z+z²+G with wt(1,1,2)(G)<4: for q=p^r and p≡1 mod 3, the unique coefficient is multinomial(q−1;(q−1)/3,(q−1)/3,(q−1)/3), nonzero by Lucas. For independently certified exchange outputs, additionally test nonzero fibers or power sums; never treat one exceptional prime as decisive.",
    "progress_signal": "An obstruction valid over every finite extension in infinitely many good characteristics, not merely a numerical discrepancy."
  },
  {
    "idea": "Prove monogenic rigidity for finite generically Galois projections of the quotient plane.",
    "why": "Merges both Galois proposals into a genuine positive special case. Existing fixed-difference lemmas support the algebraic core; finite-group linearization is a substantial separate bridge.",
    "compute": "First prove that A=S[h] implies the difference ideal of a deck transformation g is (g(h)−h). In a linearized plane chart, principality forces each nonidentity element to be a reflection, making the group cyclic. Then prove that ℂ[s,t^m][h]=ℂ[s,t] forces h=ct+H(s,t^m), c≠0, and explicitly complete the resulting defining polynomial.",
    "progress_signal": "A compiled cyclic power-basis rigidity theorem, followed by a clearly isolated linearization-dependent Galois criterion."
  },
  {
    "idea": "Classify all generators for the quadratic exchange projection before searching further presentations.",
    "why": "A bounded algebraic pilot replaces unbounded generator searches. These quadratic exchange bases are distinct from the cubic base maps already excluded in the log.",
    "compute": "For U=t+s² and V=s+t², verify that the unequal-pair ring is ℂ[S,S⁻¹,d]. Express the divided difference of h in the ℂ[U,V]-span of 1, S and U+(S²−S⁻¹)/2. Combine its required unit form λS^k with 4V=4US²−S⁴+S⁻² and parity to prove k∈{0,1}.",
    "progress_signal": "A complete classification h=λs+A or h=λt+A, rather than another degree-limited search."
  },
  {
    "idea": "Resolve singular quartic boundaries and test the integral intersection determinant.",
    "why": "Merges the duplicate boundary-lattice proposals and addresses singularities at infinity rather than revisiting smooth closures. The example is checkable, but the Lean geometry bridge is very expensive.",
    "compute": "Establish d|det E|=m² when the hyperplane boundary is mC and the resolved boundary is a Picard basis. Test F₄=(xz−y²)² and F₃=x³−z³: on the conic parametrization the cubic becomes s⁶−t⁶, giving six ordinary nodes independently of lower terms. Their exceptional determinant is 64, whereas d=4 and m=2 require 1.",
    "progress_signal": "Verified local node calculations and a conditional lattice contradiction, with normality, resolution and the Picard-basis argument explicitly discharged before claiming exclusion."
  }
]
