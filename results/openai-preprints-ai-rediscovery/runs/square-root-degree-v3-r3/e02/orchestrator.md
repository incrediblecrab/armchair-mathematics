{
  "action": "deepen",
  "reason": "The twelve-input profile already clears the amplification threshold. The missing step is Boolean realizability with individual Fourier zeros; another orbit-summed search cannot decide it.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Search for a balanced gate with four heavy and eight light inputs, targeting heavy and light singleton sums (A,B)=(3/4,5/4), without assuming permutation invariance.",
    "why": "Fixing the light input y leaves a Boolean function on four heavy bits of degree at most two. Its truth table belongs to a catalogue obtainable by filtering just 65,536 tables. Moreover, the vector of its six heavy-pair coefficients must be affine in y, so its values at the origin and eight neighbors determine it everywhere.",
    "compute": "Enumerate the heavy-slice catalogue with exact Walsh coefficients. Search the nine determining pair vectors, rejecting a branch as soon as a forced vector has no catalogue entry. For each surviving assignment, select one compatible slice per light input and impose balance, (A,B), and the remaining individual Walsh zeros: light degree at most three for each heavy-singleton coefficient and at most five for the heavy-slice mean. Verify any witness by a full integer Walsh transform before formalizing the recursion. If the target pair is infeasible, reuse the constraints to search all attainable nonnegative pairs with A√ρ+B>ρ, where ρ=1+√2."
  }
}
