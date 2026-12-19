[
  {
    "idea": "Test the S₅ type (2,1,1,1) in multilinear degree (1,1,1,1,1,1), then on seven rows.",
    "why": "Alternating the first four columns while removing the full five-column alternant isolates one multiplicity space for (2,1,1,1). Unlike the tested sign block, it retains a distinguished fifth column: deleting a subset from that column need not cancel against deleting it from an alternating column.",
    "compute": "Encode monomials as assignments of row labels to five boxes. Alternate boxes 1–4 and take the kernel of the full S₅ alternator. For every nonempty subset S contained in a box B, delete S with coefficient 1+q|B∖S|, restoring alternating order with its sign. On six rows the full projected stack is only 584×410. On seven rows, restrict further to the −1 eigenspace of the swap of row labels 1 and 2 to exclude the one-row polarization.",
    "progress_signal": "Compute the classical rank r over ℚ. Record row and column indices of an (r+1)-minor nonzero at q=1 or 2 modulo 101. This proves a formal multiplicity loss; a modular rank tie does not prove equality."
  },
  {
    "idea": "Test harmonics linear in the second row for G(3,4), after removing all polarizations of one-row harmonics.",
    "why": "Classically, the equations involving the second row come from the differentials of the one-row power sums. The deformation must preserve their dependencies with the pure first-row equations. This tests a different mechanism from the balanced bidegrees in the log.",
    "compute": "Fix residues r=(0,1,2,2) and bidegree (4+3B,1), B=3,…,6. Index divided-power coefficients c[u,i] by the monomial y_i x^(u−e_i), where u=r+3b, |b|=B and u_i>0. Impose Σ_i u_i c[u,i]=0 for each u: this is the kernel of Σ_i x_i∂_{y_i}, leaving at most 252 unknowns. For k=1,…,B put s=3k and take every v=r+3a with |a|=B−k. The pure equations are Σ_j(1+qv_j)c[v+s e_j,i]=0 for v_i>0; the mixed equation is Σ_j(1+qv_j)c[v+s e_j,j]=0. These exhaust the feasible derivatives.",
    "progress_signal": "For the resulting pencil M₀+qM₁, seek rational vectors h and L with M₀h=0, LM₀=0 and LM₁h≠0. This certifies that h cannot lift even to first order, hence that the formal kernel is smaller in this row highest-weight space. If the pairing vanishes, test for a larger minor instead."
  },
  {
    "idea": "Test the unique Steenrod word beyond the seven-factor truncation in the one-row S₇ hook (5,1,1), degree 11.",
    "why": "The hook fake degree is t³ times the Gaussian binomial [6 choose 2]ₜ, so the classical multiplicity in degree 11 is exactly one. The lowest copy is in degree 3. Thus the only word with more than seven factors that can reach degree 11 from a classical harmonic in this hook is P(q,1)⁸ applied to that lowest copy.",
    "compute": "Use the primitive Young projector that symmetrizes {1,2,3,4,5} and then alternates {1,6,7}; the lowest seed is the Vandermonde on x₁,x₆,x₇. Write R_d for its image in degree d. Rather than expand the eight-factor word, form the entire formal hit matrix [P(q,1)R₁₀ | P(q,2)R₉] in R₁₁, using (1.3). Its size is 99×110: the target dimension is 99 and the source dimensions are 66 and 44. The two operators suffice for nonzero q by the commutator relation.",
    "progress_signal": "A 99×99 minor nonzero at any integer q modulo a prime certifies a counterexample: the full classical hit rank is only 98. This test also has a conclusive negative outcome: ranks below 99 at 100 distinct exact rational evaluations force every maximal minor to vanish identically, since its degree is at most 99."
  }
]
