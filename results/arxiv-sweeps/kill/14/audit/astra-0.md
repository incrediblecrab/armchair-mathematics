{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "Open problem 3. Are slides general: for an arbitrary bad pair, are there always two competing chains which differ by moving one step from the beginning to the end, as in Example 4.2? To answer this, one would need to understand the mixed moves in Table 4 and the shift between the chains X and Y.",
  "reason": "Lemma 1.2’s proof says “supp D_u^w is the union of the sets supp m_C”, so the factorial normalization is immaterial and two distinct maximal supports certify badness. Lemma 1.2(1) gives “supp m_{C′} ⊆ supp m_C if and only if g_C(W) ⩽ g_{C′}(W) for every window W”, making support-maximality exactly Definition 1.7’s “minimal, in the componentwise order”. Lemma 4.2 describes “sliding a value swap”, and Example 4.2 specifies that “the three common labels keep their order”; no two of the 18 competing chains admit that move, even allowing the moved label to stay fixed. The endpoints have 1 and 7 inversions, and along a chain the sorted first three entries must stay componentwise between (1,2,4) and (1,3,5). Thus each of the four internal S₃ chains interleaves freely with the value swaps (2 3), (4 5) and the position swap t₄₅, giving 4·6!/3! = 480 saturated chains of length six. Table 2 counts “Bad pairs and bad permutations in Sₙ”, and Observation 4.6 concerns “the six cubes in Table 3”; neither records this no-slide obstruction.",
  "check_next": "Compare the window vectors of the 480 interleavings, retaining ties: the maximal supports should have the common position swaps {t₁₂,t₁₃,t₁₅,t₂₃,t₄₅}, plus t₁₄ (11 chains) or t₂₅ (7 chains). A slide between types would have to start with t₁₄ or t₂₅, neither an upward cover from 12435. Within a type, the same values would have to exchange the same positions at both ends, impossible because u⁻¹w = (1 5 2 4 3) has no 2-cycle."
}
