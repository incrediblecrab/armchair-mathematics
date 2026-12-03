{
  "action": "deepen",
  "reason": "The evidence favors (2). A tope-shelling argument could settle the remaining flat-support question for all oriented matroids without relying on the scope of the cited inverse formula.",
  "hypothesis": {
    "idea": "For a central oriented matroid, set u(F,P)=Σ_{Q:F∘Q=P} V(P,Q)e_Q. For F≤P with nonempty J=z(F), put P′=F∘(−P). Prove the row identity Σ_{F≤G≤P}(−1)^{rk z(G)}u(G,P)=b_J u(F,P′).",
    "why": "Check the coefficient of e_Q in a tope-poset shelling of the restriction to J based at Q|J. The condition G∘Q=P selects exactly the faces first appearing at P|J. Their alternating sum should vanish in the first chamber (include the empty face) and each intermediate chamber. In the last chamber, P|J=−Q|J, only the tope is new and V(P,Q)=b_J V(P′,Q).",
    "compute": "Verify this coefficient identity for nonsimplicial topes using the oriented-matroid shelling theorem. Pair the equations for P and P′: their two-by-two coefficient determinant is 1−b_J². Descend from u(P,P), a Varchenko row, to u(0,P)=e_P. This would give the full inverse using only flat denominators, exactly the input the existing multiplicity recursion needs."
  }
}
