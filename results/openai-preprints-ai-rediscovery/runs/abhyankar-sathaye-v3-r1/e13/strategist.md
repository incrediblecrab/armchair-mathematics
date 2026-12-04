[
  {
    "idea": "Toward P, recover a shared coordinate by factoring the directional Hessian rather than guessing an axis.",
    "why": "Expand D_v²F in the ambient variables. If its coefficient quadrics in v share a linear factor ℓ(v), then in coordinates u=ℓ(x), y along ker ℓ, one has F=b(u)+Σ a_i(u)y_i. If some a_i is nonzero, the a_i have no common root: a common root α would make F−b(α) divisible by u−α with a nonconstant cofactor, contradicting allFibers_irreducible. Thus the coefficient row is unimodular over ℂ[u]; Bézout operations straighten F while fixing u.",
    "compute": "Prove the two-entry row case in Lean using a 2×2 Bézout matrix. Test axis recovery on u²y+(u³+1)z+b(u) after an invertible linear change hiding u. For nonlinear chart changes, use the common-factor condition as the equation to solve.",
    "progress_signal": "A verified positive case in which neither coefficient is a unit, and an exact test that returns the axis or rules out every linear axis of this type in the current chart. The general gap is finding a chart that passes."
  },
  {
    "idea": "Toward not-P, construct a determinantal hypersurface with a critical point built in and a polynomial quotient certified by maximal minors.",
    "why": "Set M(x)(s,t)=B(s,t)+(sI+L(t))x for x in ℂ⁴, t in ℂ³, and a nilpotent pencil L. On the chart s=1, the kernel equation has the polynomial solution x=−(I+L(t))⁻¹B(1,t). If the last three columns of M have maximal minors generating 1, they complete to a determinant-one matrix; its inverse recovers t polynomially modulo det M. Thus the quotient is ℂ[t]. Writing M=B+Σx_iD_i, the constraints tr(B⁻¹D_i)=0 make the origin a critical point of det M, impossible for a coordinate.",
    "compute": "Start with L(a,b,c)=a(E12+E23)+b(E21−E32)+cE14, where Eij are matrix units. Solve the trace equations linearly in H=B⁻¹. Narrow the search before Gröbner testing: for bc≠0, im L is the first three-coordinate hyperplane, so the fourth component of B(0,a,b,c) must be a nonzero multiple of b or of c to avoid a kernel at s=0.",
    "progress_signal": "For a surviving rational B, a Bézout identity for the four maximal minors gives an explicit quotient inverse and hence a candidate for answer_notP. A rank-drop point instead rejects that B exactly."
  },
  {
    "idea": "Test independently certified polynomial quotients for noncoordinateness using the ramified double cover W²=F, even when every fiber is smooth.",
    "why": "If F is a coordinate, the cover ring is polynomial, hence factorial. If F modulo an irreducible h is a square, h is not prime in the cover. Factoriality would then force a factor with norm A²−FB²=c h for a nonzero scalar c, since the norm of h is h² and unit norm implies unit. If deg h<deg F and the top form of F is nonsquare in the fraction field, that norm equation is impossible: for B≠0 the highest terms cannot cancel, and for B=0 the norm is a square.",
    "compute": "Formalize the odd-degree case first. Test F=y²+x+x³z² with h=x: the square restriction is immediate, yet the gradient never vanishes. Then implicitize split parametrizations with a square first component and a supplied polynomial left inverse; test the resulting F modulo the first ambient variable.",
    "progress_signal": "A noncoordinate certificate on the smooth control without claiming its quotient is polynomial. The same certificate on an implicit equation with a verified quotient inverse would refute P."
  }
]
