{
  "action": "deepen",
  "direction": "bound",
  "reason": "Target the three-variable case with a shared coordinate x. The existing base-change lemma supplies polynomial-line quotients on every x-fiber. Prove that a coordinate mate over ℂ(x) then descends to ℂ[x], without assuming any degree bound or invoking the Jacobian conjecture.",
  "hypothesis": {
    "idea": "Write R=ℂ[x][y,z]. Assume ℂ(x)[F,G]=ℂ(x)[y,z] and ℂ[y,z]/(F_a)≃ₐ[ℂ]ℂ[t] for every specialization x=a. Clear denominators in G. Its Jacobian J=∂(F,G)/∂(y,z) is then a nonzero polynomial in x alone. Use deg J as the termination measure.",
    "why": "At a root a of J, the derivation D=Jac(F_a,−) kills G_a. It induces a nonzero derivation on the quotient line: some partial derivative of F_a is nonzero and has degree below deg F_a. Its kernel on ℂ[t] is ℂ. Hence G_a=c+F_a H with D(H)=0; induction on total degree gives G_a∈ℂ[F_a].",
    "compute": "Formalize that kernel lemma first. Choose h with G_a=h(F_a), replace G by (G−h(F))/(x−a), and prove the generic chart is unchanged while J is divided by x−a. Once J is constant and nonzero, every specialized pair is algebraically independent. Use that injectivity to cancel each x−a from denominators in the generic inverse expressions for y and z. This proves descent; existence of the generic mate remains a separate obligation."
  }
}
