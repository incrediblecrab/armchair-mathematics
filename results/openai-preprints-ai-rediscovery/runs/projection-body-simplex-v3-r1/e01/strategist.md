[
  {
    "idea": "Target `answer_notP` with the explicit witness K = T₁₀ × T₁₀ in E 20, using the first and last ten coordinates as blocks.",
    "why": "For polytopes, Cauchy's facet formula gives Π(A × B) = (|B| ΠA) × (|A| ΠB), so R is multiplicative. The simplex value S_d = (d+1)d^d/d! satisfies S₁₀² > S₂₀.",
    "compute": "The outward facet area vectors of T_d are −eᵢ/(d−1)! and 𝟙/(d−1)!. Every d-element subset has absolute determinant 1/((d−1)!)^d, so the projection zonotope has volume (d+1)/((d−1)!)^d. Using |T_d| = 1/d! gives S_d.",
    "progress_signal": "The strict comparison reduces to the Lean arithmetic target `21 * 2^20 < 121 * Nat.choose 20 10`: its two sides are 22020096 and 22355476. This isolates an exact witness before formalizing any projection geometry."
  },
  {
    "idea": "Prove the needed lower bound for ΠK by translation overlap, without Cauchy's facet formula or a product theorem for projection bodies.",
    "why": "For unit u and t > 0, slicing K into intervals parallel to u gives |K| − |K ∩ (K+t u)| ≤ t · projectionVolume K u: each nonempty fiber loses at most length t. The overlap of two translated simplices is explicitly computable.",
    "compute": "Put γ(v) = max(Σᵢ max(vᵢ,0), Σᵢ max(−vᵢ,0)) and V = 1/m!. For small t > 0, T_m ∩ (T_m+t v) is the translate by t v⁺ of (1−tγ(v))T_m. For K = T_m × T_m and u = (v,w), the overlap volume is therefore V²(1−tγ(v))^m(1−tγ(w))^m. Divide the loss by t and take the right limit to get projectionVolume K u ≥ mV²(γ(v)+γ(w)).",
    "progress_signal": "First prove the translated-intersection identity from the coordinate inequalities defining T_m. Since γ is the support function of Q_m = conv([0,1]^m ∪ [−1,0]^m), the resulting bound gives the concrete inclusion (mV²)(Q_m × Q_m) ⊆ ΠK."
  },
  {
    "idea": "Bound the comparison simplex from above using only coordinate and coordinate-difference directions; no formula for its arbitrary projections is needed.",
    "why": "With c = 1/(d−1)!, testing ±eᵢ and ±(eᵢ−eⱼ)/√2 in the formal definition forces |xᵢ| ≤ c and |xᵢ−xⱼ| ≤ c. These inequalities say exactly that x lies in cQ_d: the range of {0,x₁,…,x_d} is at most c.",
    "compute": "The coordinate projection of T_d is a standard (d−1)-simplex. For the difference direction, eᵢ and eⱼ both project to (eᵢ+eⱼ)/2, orthogonal to the remaining coordinate edges and of length 1/√2. Thus the two projection measures are c and c/√2. Compute |Q_d| = d+1 by partitioning according to which of 0,x₁,…,x_d is minimal: each region is a determinant-one-in-absolute-value affine image of the unit cube, with overlaps only on null hyperplanes.",
    "progress_signal": "Formalize the two projected vertex lists and the cube partition separately. They give R(T₂₀) ≤ S₂₀; the same cube partition applied to the translation-overlap inclusion gives R(K) ≥ S₁₀². These one-sided bounds suffice for the strict counterexample."
  }
]
