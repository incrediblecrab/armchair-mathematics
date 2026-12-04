[
  {
    "idea": "Toward P: construct an invariant graph using a compact off-diagonal block. Write S = T + λI = [A B; C D] on E ⊕ F, with both summands nonzero, and seek a contraction X : E → F whose graph is invariant.",
    "why": "The graph transform Φ(X) = (C + DX)(A + BX)⁻¹ is weak-operator continuous on the contraction ball if B is compact and the inverses are uniformly bounded: weak convergence of X gives strong convergence of BX and then of the inverses. If Φ preserves the ball, a fixed point gives an invariant graph for T. This does not require separated spectra or a commuting projection.",
    "compute": "Prove the sufficient certificate S*JS ≥ βJ, β ≥ 0, J = diag(I,−I), with A invertible and ‖A⁻¹‖‖B‖ < 1. Use Brouwer on finite compressions of Φ and pass to a weak-operator limit. Then, under the no-invariant-subspace hypothesis, take sparse orthonormal approximate eigenvectors of T* at a spectral point with square-summable residuals. Their closed span E makes B Hilbert–Schmidt with arbitrarily small norm.",
    "progress_signal": "Establish the fixed-point certificate and the small-B reduction separately. The remaining positive-direction target is precise: choose the splitting and shift to obtain the cone inequality. Small B alone does not imply it."
  },
  {
    "idea": "Toward not-P: construct a transitive subquotient of the ternary W rather than trying to prove W itself transitive. It suffices to rule out one balanced cut: a closed invariant M with ‖P_M 1‖² = 1/2, for the unit constant function 1.",
    "why": "In a maximal chain of closed invariant subspaces, projection mass at 1 respects increasing joins and decreasing meets. If mass 1/2 is omitted, the join below it and the meet above it form an adjacent pair L < U. The induced operator on U/L has no proper nonzero closed invariant subspace by maximality. It is infinite-dimensional: otherwise Cayley–Hamilton gives a nonzero p with p(W)U ⊆ L, contradicting polynomial stripping. Thus this quotient would refute P even if W has many invariant subspaces.",
    "compute": "Prove the chain-gap lemma and the exact one-vector cut test: a balanced cut exists iff some unit h ⟂ 1 satisfies ⟨Wⁿ(1+h),1−h⟩ = 0 for every n ≥ 0. Forward, take h = 2P_M 1−1; backward, take the closed polynomial orbit of 1+h. At cylinder sizes 3, 9 and 27, pin one nonzero Haar coefficient of h and bound the shell energy forced by these equations. Retain the unresolved tail as a Gram matrix and bound the discarded carry edge in operator norm.",
    "progress_signal": "The first deliverable is a conditional counterexample with an explicit quotient operator. A decisive computational target is a forced shell-energy sum exceeding 1 for every possible nonzero prefix pin. Infeasibility only for cylinder-supported h does not count."
  },
  {
    "idea": "Test the remaining compact-commutant possibility for W by combining weak recurrence with norm collapse of the third power, without Fourier analysis of commuters.",
    "why": "Put d = 3ᵐ and S_m = −3X_m². The logged formulas give S_m → I weakly, ‖S_m‖ ≤ 3 and ‖X_m³‖ = ‖W^(3d)‖/‖W^d‖³ = 2^(−2d). Hence ‖S_m³‖ ≤ 27·2^(−4d). Factoring I−S_m³ shows that liminf ‖(I−S_m)z‖ ≥ ‖z‖/13 for every z, although (I−S_m)z tends weakly to zero.",
    "compute": "Formalize the abstract power-collapse estimate first. For B commuting with W and any compact K, apply it to z = Bx. Commute B past I−S_m, use K(I−S_m)x → 0 in norm, and bound ‖I−S_m‖ by 4. Check the ternary floor-sum ratio separately.",
    "progress_signal": "The target is the quantitative bound ‖B‖ ≤ 52‖B−K‖ for every compact K. Specializing K = B rules out all nonzero compact commuters, not just Hilbert–Schmidt ones. This closes a candidate-specific question, not either theorem about P."
  }
]
