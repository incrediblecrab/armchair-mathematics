{
  "action": "deepen",
  "direction": "P",
  "reason": "Turn the reported Choi pencil into a size bound for a whole family: prove that every uniformly positive quadratic matrix map admits an order-reflecting amplification with an exact Gram factorization. This would rule out all strictly positive maps in this counterexample search, without assuming the result extends to maps with zeros.",
  "hypothesis": {
    "idea": "Write Q(x)=Σᵢⱼ xᵢxⱼQᵢⱼ with Qᵢⱼ=Qⱼᵢ real symmetric of size n and Q(x)⪰δ‖x‖²I for δ>0. Let Tₖ(Y) be the compression of Y⊗I⊗⋯⊗I to Symᵏ, and B=[tr Qᵢⱼ]. The target inequality is k[Tₖ(Qᵢⱼ)] ⪰ ((k+n)δ−λmax(B))I. Thus an explicit finite k should suffice.",
    "why": "For every complex unit z, [z*Qᵢⱼz]⪰δI by splitting z into real and imaginary parts. Average this inequality tensored with the projector onto z⊗ᵏ. The normalized complex-sphere moment identity sends z*Yz to (kTₖ(Y)+tr(Y)I)/(k+n). The trace correction gives precisely the proposed bound.",
    "compute": "Prove the moment identity first in the monomial basis, using phase cancellation and the diagonal multinomial moments. Choose k≥1 with (k+n)δ≥λmax(B), factor the resulting real PSD block matrix, and derive Tₖ(Q(x))=V(x)ᵀV(x). Test Tₖ(Y) on y⊗ᵏ to prove order reflection. Then verify the block pencil with diagonal blocks sI and Tₖ(Y) and off-diagonal V(x), including s=0 where PSD forces V(x)=0 and hence x=0."
  }
}
