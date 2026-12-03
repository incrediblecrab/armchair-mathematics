{
  "action": "deepen",
  "reason": "Audit the final one-block bound. In a width-two stretch with all four edges between consecutive levels, adjacent internal vertices each have block degree 4. With one leaf each, their edge contributes 1/5, but its two stated endpoint charges total 1/(2g(5)) = √5/9 > 1/5. This is a gap in the literal edge comparison, not a counterexample to R ≥ rad.",
  "hypothesis": {
    "idea": "The level bound holds if endpoint charges are paid from padded block-edge weights first, then each arm pays for the weight lost when its root degree increases.",
    "why": "For block degree b and c=max(4,b), the padded inverse degree is at most 1/2. Telescoping the product at the two ends of each edge bounds the total loss charged to an armed root by L(b)=(b/2)max(0,1/√c−1/√(b+1)), even when both ends are armed.",
    "compute": "Prove the endpoint-charge inequality using padded weights 1/√(cc′). For each arm length a=1,2 and every b≥2, subtract L(b) from its exact edge sum and check that the remainder pays (4−b)₊/8, the 3/5 reserve if a=2, and 1/40 if b≤5. Then carry those balances through the window sum to F(d), checking singleton end levels and Mᵢ=5 without spending any reserve twice."
  }
}
