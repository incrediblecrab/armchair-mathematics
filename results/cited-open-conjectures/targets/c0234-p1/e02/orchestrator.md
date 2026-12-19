{
  "action": "deepen",
  "reason": "Make the zero-edge search conclusive. Splitting a circuit at its opposite edge reduces an exhaustive test from (q−1)^(2n) words to two lists of (q−1)^n words, without assuming that cyclic weights parametrize all circuits.",
  "hypothesis": {
    "idea": "For k=2n−4, whether an alternating increment word closes is independent of its starting edge. If the two half-walk endpoint sets from the zero edge are disjoint for any (n,q), that pair disproves the conjecture.",
    "why": "Encode an edge by the matrix M=[R,L] with columns R=(1+Σ r_(4j+2)t^(j+1), r₀t+Σ r_(4j+3)t^(j+2)) and L=(Σ l_(4j)t^j, 1+Σ l_(4j+1)t^(j+1)), summing over j≥0 and retaining coordinates through k. Equation (1) gives L←L+uR and R←R+vtL; the zero edge is I. Thus the same word takes I to W and M to MW. For even k, in each column the first discarded bottom degree equals the first discarded top degree or exceeds it by one. Both M and M⁻¹ preserve these discarded terms because M is invertible at t=0 and its lower-left entry is divisible by t. Hence MW=M through k iff W=I through k.",
    "compute": "Verify the encoding and its truncation for k≡0,2 mod 4, then test q=4 starting at n=10 and q=5 starting at n=10. From the zero edge enumerate n alternating nonzero increments starting with a left change; independently do the same starting with a right change. Intersect the sets of exact endpoint edges. A match joins to a length-2n BC because the change types differ at both joins; replay its word under (1). For an empty intersection, report (k,q), both distinct endpoint counts, and reproducible exact enumeration code. Stop each positive case at its first replayed witness and spend the remaining budget on larger n."
  }
}
