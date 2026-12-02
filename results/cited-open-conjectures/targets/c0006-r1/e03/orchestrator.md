{
  "action": "deepen",
  "reason": "At (k,ℓ)=(8,4), the conjectured value is 23 and a 22-vertex avoider is known. One unrestricted SAT instance can therefore yield either a counterexample or an exact value. The AP₄ middle-edge criterion makes this case especially suitable.",
  "hypothesis": {
    "idea": "There is a colouring of the ordered K₂₃ with neither a red MC₈ nor a blue AP₄.",
    "why": "The 22-vertex construction gives a search seed, but a 23-vertex avoider need not contain that particular colouring. Leave every edge free.",
    "compute": "For each b<d, forbid the conjunction of blue(b,d), some blue(a,d) with a<b, and some blue(b,c) with b<c<d. For red, let P₂(i,j)=red(i,j) and Pₜ(i,j)=∨_{i<h<j}(Pₜ₋₁(i,h)∧red(h,j)). Forbid P₈(i,j)∧red(i,j) for every i<j. If SAT, output the 253 edge bits in lexicographic order and independently count red MC₈ and blue AP₄ copies over all increasing 8-tuples and quadruples. If UNSAT, check the proof against the unrestricted encoding before concluding R_ord(MC₈,AP₄)=23; a timeout settles nothing."
  }
}
