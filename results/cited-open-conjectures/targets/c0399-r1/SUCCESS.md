Verifier confirmed a counterexample.

CONSTRUCTION:
Use coefficient-free A₂ ⊗ A₁ with two mutable vertices, black b and white w. The single arrow w → b is in Γ; Δ has no edges. Set b(1) = −1 and w(0) = 0. Equation (2.2) gives b(−1) = max(w(0),0) − b(1) = 1, so the state before the black update is (b,w) = (1,0). Each belt step updates b′ = max(w,0) − b, then w′ = max(b′,0) − w. The Γ-minus-Δ differences are (w,b′); count each strictly positive entry as red.

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "The orbit has 4 strictly red mutations, not the predicted 6. Its four ties are neither red nor blue under §3. This refutes the statement on the stated space of all real labelings, but not a version restricted to generic labelings.",
  "certificate": "Take coefficient-free A₂ ⊗ A₁ with the sole arrow w → b in Γ. Then n=2 and hΓ=3. From b(1)=−1 and w(0)=0, equation (2.2) gives b(−1)=max(0,0)−(−1)=1. Updating black then white gives b′=max(w,0)−b and w′=max(b′,0)−w. The resulting (b,w) cycle is (1,0) → (−1,0) → (1,1) → (0,−1) → (0,1) → (1,0). The five pre-return states are distinct, so the least period is five belt steps, also the full period h(A₂)+h(A₁)=5 from Theorem 1.1. The successive Γ-minus-Δ pairs (w,b′) are (0,−1), (0,1), (1,0), (−1,0), (1,1): 4 red, 2 blue, 4 ties, whereas hΓ·n=3·2=6."
}

