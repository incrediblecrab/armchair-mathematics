[
  {
    "idea": "Cancel inverse denominators that meet the certified zero fiber.",
    "why": "Highest priority: this would remove a hypothesis from `isCoordinate_of_single_chart` using only the quotient section, without finding a better lift. It applies to repeated factors and to denominators that are not graphs.",
    "compute": "Write E:A[T]→R with T↦F and A→R/(F) an isomorphism. First prove by induction that A[T]/(T^m)→R/(F^m) is an isomorphism, using cancellation of F. For irreducible d with d(U,0) zero or nonconstant, E(d)∣E(p) then gives p∈(d,T^m) for every m. Apply Krull intersection in the domain A[T]/(d), where T is a nonunit.",
    "progress_signal": "A Lean lemma E(d)∣E(p) ↔ d∣p. In particular, residue injectivity becomes automatic for T−a(U) with a nonconstant; the argument correctly leaves 1+T untreated."
  },
  {
    "idea": "Screen quotient-certified candidates for a full-support exposed monomial.",
    "why": "This gives a cheap, completion-independent obstruction. Unlike the unfinished quotient-cone argument, it only needs a leading derivation on the ambient polynomial ring.",
    "compute": "For n≥2, transport a partial derivative in a coordinate other than F. Take its leading component at shift maxᵢ(deg_w D(Xᵢ)−wᵢ), omitting zero images. Prove that this is a nonzero locally nilpotent derivation killing in_w(F). If that initial form is a monomial involving every variable, factorial closure forces the derivation to vanish. Test exposure by strict linear inequalities on w.",
    "progress_signal": "A Lean noncoordinate lemma that detects x+y+x²yz. That polynomial is a control only; a decisive hit needs the same obstruction on a polynomial with an independently certified quotient."
  },
  {
    "idea": "Repair a chart by dividing a residue relation, and measure repeated scalar-fiber repairs by the Jacobian.",
    "why": "This targets the failed `chart_repair_graph` step directly. Exact kernel identities can certify repairs suggested by inverse jets; the jets themselves need not terminate.",
    "compute": "For π:ℂ[U,V,T]→R, suppose π(d)≠0, each π(d)Xᵢ is in the image, and the residue kernel modulo π(d) is (d,V−p), with d,p∈ℂ[U,T]. Decompose each cleared numerator in this ideal and cancel π(d): π(U), π(T), and π(V−p)/π(d) generate R. For d=1−F/c and a plane coordinate v in the residue kernel, conjugate division of v by d by its plane coordinate change; prove b′≡b mod F and d·J(b′)=J(b).",
    "progress_signal": "Recover y for V=xF+(1+xF²)y using d=1+UT². Separately, with d=1−F, repair (x,x²+d²(y−x²)) twice and obtain Jacobians d², d, 1. Neither example requires assuming arbitrary bad kernels contain a coordinate."
  },
  {
    "idea": "Use two intersecting coordinate lines to eliminate an entire exchange family.",
    "why": "This has a short algebraic first step and screens more than individual shear words. For F=z−xyQ, the quotient presentations modulo x and modulo y remember the displayed generators, not just abstract isomorphism types.",
    "compute": "Assuming the quotient B is a polynomial plane, Abhyankar–Moh–Suzuki applied to B/(x)=ℂ[y] gives B=ℂ[x,w]. Now B/(y)=ℂ[x] via a map fixing x. If w maps to P(x), the kernel is both (y) and (w−P(x)); hence y is a scalar multiple of w−P(x). Thus x,y generate B. Its defining ideal is a graph ideal, and reducing its generator modulo x fixes the scalar.",
    "progress_signal": "First formalize the mate argument with B=ℂ[x,w] supplied. The unconditional family result still needs the first straightening theorem; it would show Q is independent of z."
  },
  {
    "idea": "Run one exchange search with exact quotient certificates and a staged noncoordinate test.",
    "why": "This is the most direct counterexample search. Nonlinear–nonlinear exchanges are new territory; linear-divisor exchanges are worth retaining only outside the already certified fixed-divisor and additive-action families.",
    "compute": "Start from an explicit coordinate E and factor Z−E=p(q(Z)). For AZ⁴+BZ³+CZ²+DZ+L, test b=B/(2A) polynomial and D=b(C−Ab²); then q=Z²+bZ and p=AZ²+(C−Ab²)Z+L work. Form G=U−q(p(U)) and test ∇G=0, sG=1 exactly. For surviving linear exchanges p=aU with q=Z²+bZ+h, also test smooth fibers: Δ_c=(1−ab)²−4a²(h+c) gives χ_cpt(G=c)=2−χ_cpt(V(a))−χ_cpt(V(Δ_c)). Count branches at infinity as well as affine singularities.",
    "progress_signal": "A new exchange pair with a checked inverse for the completion of E, plus either an exact off-zero critical point of G or a fiber Euler characteristic different from 1. Exchange alone certifies only the zero-fiber quotient."
  },
  {
    "idea": "Classify exceptional centers when a generic three-variable chart has a squarefree scalar denominator.",
    "why": "This addresses the missing coordinate-in-the-residue-kernel step under a concrete, stronger denominator bound. It costs more than individual chart repairs because straightening a curve center requires geometry.",
    "compute": "Start with A=ℂ[T,U,V]⊂R, T=F, t=T−c, and tXᵢ∈A. If the residue kernel in ℂ[U,V] is (h), prove R=A[h/t]≅A[W]/(tW−h). Smoothness forces h=0 smooth by inspecting W=0. The complement of t=0 has Euler characteristic zero, so the exceptional cylinder forces χ_cpt(V(h))=1. Use primality of F−c for irreducibility, then straighten the resulting affine line. Treat a point center by dividing both translated parameters.",
    "progress_signal": "An exact one-root presentation and completion for each center type. Only then pass to several simple roots, where Euler additivity must force equality at every curve center."
  },
  {
    "idea": "Retain involution symmetry when degenerating locally nilpotent derivations.",
    "why": "Several proposed cones admit ordinary locally nilpotent derivations but share one elementary obstruction to a commuting one. The cone calculation is inexpensive; transporting it to perturbations is the costly part.",
    "compute": "In ℂ[x,y,z]/(z^(2k)−x^a y) with z↦−z, a commuting derivation has D(z) in the odd part, hence divisible by z. Local nilpotence forces D(z)=0; factorial closure applied to x^a y then kills x and y. Contrast D(x)=0, D(z)=x^a, D(y)=2k z^(2k−1). Next prove that a filtration-preserving involution commutes with the leading symbol of a commuting derivation.",
    "progress_signal": "A formal cone lemma followed by an exclusion under an explicit reflection eigenchart. Removing the eigenchart hypothesis requires proving reflection linearization applies on the polynomial-plane quotient; it does not follow from the graded calculation."
  },
  {
    "idea": "Exploit filtration-preserving normal Jacobian derivations without requiring local nilpotence.",
    "why": "This keeps lifts rejected by the nilpotence test, including the logged example with D(F)=1+F. The weighted-degree bound is checkable for a given lift; its existence in general is not assumed.",
    "compute": "Under Σdeg_w(bᵢ)≤Σwⱼ, show the Jacobian derivation preserves finite filtration pieces and D(F)=c+λF. For λ≠0 put H=1+(λ/c)F. First prove the graded lemma: if H has degree 1 in a ℤ-graded domain, reduction modulo H−1 is injective on each homogeneous piece, by comparing the extreme degrees of (H−1)q. If degree-zero residues generate the quotient, deduce R_d=H^dR₀ for d≥0.",
    "progress_signal": "Recover the positive-degree divisibility statement on F=z, b=(x(1+z),y). A completion criterion still needs the passage from the locally finite derivation to a grading with polynomial eigen-coordinates."
  },
  {
    "idea": "Measure birationality of a section chart by the zeros of F at infinity.",
    "why": "This separates two failures that require different repairs: a chart of field degree greater than one has no rational inverse to clear, whereas a degree-one chart can still have inverse denominators.",
    "compute": "On the smooth projective model of the generic section curve, the affine zero of F is simple and rational by the quotient section. Count the remaining zeros with multiplicity and residue degree. For S=y+x^m, T=z−x^(m+1), V=x+S²+Tx^r, r=m−1≥1, compute T=(V−S²−x)/x^r over ℂ(S,V). The boundary zero at infinity contributes r−1.",
    "progress_signal": "Distinguish r=1, where a denominator repair suffices, from r>1, where the lift must change. This is a lift-selection diagnostic, not a bounded-degree refutation of P."
  },
  {
    "idea": "Exclude isolated weighted leading singularities by the topology of regular fibers.",
    "why": "This could yield unconditional family exclusions even when the leading cone admits additive actions. It ranks last because the topological comparison is substantially more expensive to formalize than the algebraic first step.",
    "compute": "For h=xy+z³+w⁴ of weights (6,6,4,3), prove that every lower-weight perturbation has Jacobian algebra of length 6 using initial partials y,x,3z²,4w³. Establish the gradient bound at infinity by weighted rescaling before invoking a tame-fiber theorem; do not assume regularity at infinity from the quotient hypothesis.",
    "progress_signal": "A length-six calculation and a justified regular-fiber Euler characteristic of −5 would exclude a polynomial zero-fiber quotient, since that quotient would make zero regular with fiber Euler characteristic 1."
  }
]
