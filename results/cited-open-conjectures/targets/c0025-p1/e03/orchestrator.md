{
  "action": "deepen",
  "reason": "Target an untested action where the Weyl-group derangement proportion is only 1/3. At q=2, nonregular elements can change that proportion, and a single subgroup class fusion can decide the actual permutation action exactly.",
  "hypothesis": {
    "idea": "Test F₄(2) on the cosets of its standard B₄(2) subgroup H ≅ Sp₈(2).",
    "why": "The quotient W(F₄)/W(D₄) is S₃, and W(B₄) is the inverse image of a point stabilizer. Thus only the two 3-cycles in the quotient miss every conjugate of W(B₄). This identifies a promising action but is not a certificate for the finite group.",
    "compute": "Obtain the class fusion for the embedding Sp₈(2) ≤ F₄(2), or use its coset permutation character. List every F₄(2) class absent from the fusion image (equivalently, every class where the character vanishes). Sum their class sizes to obtain D and compare 325D with 89|F₄(2)|. If only candidate fusions are available, do not select one arbitrarily: establish the result for every admissible fusion or resolve the embedding."
  }
}
