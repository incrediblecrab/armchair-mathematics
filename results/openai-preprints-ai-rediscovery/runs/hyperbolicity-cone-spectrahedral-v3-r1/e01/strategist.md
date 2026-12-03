[
  {
    "idea": "Reduce the positive direction to homogeneous multiaffine real-stable polynomials by taking linear sections.",
    "why": "For positive degree, choose a basis of directions inside the hyperbolicity cone summing to e. In these coordinates p is real stable; polarizing each coordinate gives a multiaffine stable polynomial Q that specializes back to p on the block diagonal. The useful operation is a linear preimage, not a projection: spectrahedrality survives the former.",
    "compute": "First prove in Lean that `linePolynomial (MvPolynomial.rename f Q) e x = linePolynomial Q (e ∘ f) (x ∘ f)` by polynomial induction. Then transfer a pencil for Q to the diagonal section by summing its coefficient matrices over each fiber of f.",
    "progress_signal": "A checked theorem transferring spectrahedrality from any Q to its diagonal specialization, without assuming stability. This isolates the remaining work: the change to cone coordinates and stability-preserving polarization."
  },
  {
    "idea": "Construct a pencil for every homogeneous hyperbolic quadratic, including degenerate ones, without taking a matrix square root.",
    "why": "Normalize the quadratic q so q(e)=1 and write q(te−x)=t²−2b(x)t+q(x). Real-rootedness gives D(x)=b(x)²−q(x)=xᵀHx with H positive semidefinite. Both roots are nonnegative exactly when b(x)≥0 and D(x)≤b(x)².",
    "compute": "Use the linear block pencil M(x)=[[b(x), xᵀH], [Hx, b(x)H]]. Writing b=b(x), verify the identity b·(s,y)ᵀM(x)(s,y)=(b²−D(x))s²+(by+sx)ᵀH(by+sx). For b>0, taking y=−sx/b tests necessity. For b=0, test (1,−x) and use D(x)=0 iff Hx=0.",
    "progress_signal": "A checked block-matrix lemma `M(x).PosSemidef ↔ 0 ≤ b(x) ∧ D(x) ≤ b(x)^2` for arbitrary PSD H. Combined with the quadratic expansion, it proves the degree-two restriction of `answer_P`."
  },
  {
    "idea": "For the negative direction, force a determinant factor for pencils of arbitrary size using a rational boundary patch.",
    "why": "After removing the common kernel, a representing pencil L has L(e) positive definite, so its determinant is nonzero and vanishes on the cone boundary. If an irreducible p divides this determinant, the quotient must itself be hyperbolic with cone containing Λ(p,e). A counterexample must exclude every such determinantal multiplier, not just powers of p.",
    "compute": "Start with p(u,v,w,z)=uvw+z(uv+uw+vw). For positive u,v,w, its boundary graph is z=−uvw/(uv+uw+vw), as witnessed by the pencil diag(u,v,w)+z·11ᵀ. Prove the reusable lemma: if coprime a,b define a graph z=−b/a and D vanishes there over an open box with a≠0, clearing denominators and applying Gauss's lemma gives az+b ∣ D.",
    "progress_signal": "The graph lemma applied to this cubic certifies that every representing pencil has size at least three, matching the displayed pencil. It tests the obstruction on a sharp example without mistaking a size bound for a proof of `answer_notP`."
  }
]
