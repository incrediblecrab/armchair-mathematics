{
  "action": "deepen",
  "reason": "The evidence favors (3), but a failed partition certificate is not a near-counterexample. Search the actual spectral objective while allowing both the K₅-free core and its blow-up weights to change.",
  "hypothesis": {
    "idea": "A weighted K₅-free core outside the prescribed circular and Kneser families may have s⁺/n² > 9/16.",
    "why": "For core adjacency B and proportions zᵢ² with ∑zᵢ²=1, put C=diag(z)Bdiag(z). Then √s⁺(C)=max⟨C,X⟩ over PSD X of Frobenius norm one. Holding X fixed makes the objective linear in the edges and quadratic in z, so both search steps optimize a genuine lower bound.",
    "compute": "Use multiple starts on 10–20 cells. Set X=C₊/‖C₊‖F. Optimize B with edge scores zᵢzⱼXᵢⱼ, allowing at most nine edges on each five-set. Omit nonpositive-score edges, then update z to a nonnegative unit leading eigenvector of B∘X and repeat. For any strict crossing, approximate z proportionally by integers tᵢ and use blow-up sizes tᵢ². Enumerate the occupied core's clique number and certify with a rational Gram matrix Q: for L=diag(t)Bdiag(t) and n=∑tᵢ², verify ⟨L,Q⟩>0 and 16⟨L,Q⟩²>9n²‖Q‖F². This proves a violation without rounding eigenvalues; a search plateau proves nothing."
  }
}
