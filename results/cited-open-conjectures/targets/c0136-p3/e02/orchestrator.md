{
  "action": "deepen",
  "reason": "At both g=10 and g=11, exponent 5 is already attained for p=5. The only possible failure is an excess, and an exhaustive search needs just 8,614 tuples across both genera.",
  "hypothesis": {
    "idea": "A tuple outside the tested two-τ₁₂ family at g=10 or g=11 has reduced denominator divisible by 5⁶.",
    "why": "The conjectured exponent is 5 at both genera. One such tuple refutes it; exhausting all tuples without a hit proves equality at both.",
    "compute": "Enumerate all 3,010 partitions of 27 and 5,604 partitions of 30, adding one to each part to obtain the exponents. Evaluate each tuple by exact memoized DVV with labelled multiplicities. For any hit, retain the tuple and reduced fraction and verify it independently by KdV. If there is no hit, factor the LCM of the reduced denominators at each genus; this also checks every prime p≥5 without further intersection evaluations."
  }
}
