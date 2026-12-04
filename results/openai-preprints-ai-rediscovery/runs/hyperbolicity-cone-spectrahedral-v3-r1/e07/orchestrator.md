{
  "action": "deepen",
  "reason": "Test a new counterexample family where a Schur complement gives a necessary condition on pencils of every size. The key distinction is that a non-SOS biquadratic form rules out the obvious pencil, but not an arbitrary positive linear map on its matrix variables.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Use the Choi quadratic matrix Q(x), with diagonal entries x_i²+x_{i−1}² cyclically and off-diagonal entries −x_i x_j. For symmetric Y, set p(s,Y,x)=det(sY−Q(x)) and e=(1,I,0). The line polynomial is the characteristic polynomial of the symmetric block matrix with diagonal blocks sI,Y and off-diagonal block √Q(x). Thus p is hyperbolic, and for s>0 its cone is exactly Y ⪰ Q(x)/s.",
    "why": "At (1,0,0), compress any candidate pencil to the kernel of its PSD value and take the Schur complement along (1,ε²Y,εx). This should force finite-dimensional linear maps T and V satisfying Y ⪰ Q(x) iff T(Y) ⪰ V(x)ᵀV(x) for every x,Y. Conversely, such maps give a block pencil. This isolates the arbitrary-size obstruction without any assumption on a determinant multiplier.",
    "compute": "Prove the equivalence first, using a shift by δI before taking the limit so singular boundary points are covered. Normalize T(I)=I. For each unit y set K_y=ker T(I−yyᵀ); test Y=Q(x)+I−yyᵀ to derive yᵀQ(x)y = ‖V(x)|K_y‖². Use the exact zero pairs of the Choi form to constrain V(x) on these spaces. A contradiction must hold for every T, not just T equal to the identity."
  }
}
