{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§II.B, immediately after Corollary 1: “For prime d, Corollary 1 follows from two entropy formulas of Osthus, who asked whether CSS states realize the entropy vectors of all stabilizer states [23, Ch. 6]; for every d, it answers this question for cones.”",
  "reason": "The five-cycle answers the exact question negatively without contradicting Corollary 1: “Then 2S is the entropy vector of a CSS state of 2m qudits of dimension d.” With label 0 as purifier, the five independent commuting generators XᵢZᵢ₋₁Zᵢ₊₁ (indices modulo 5) define a pure qubit stabilizer state; every singleton cut has rank 1, and the two pair types {0,1} and {0,2} have cut rows (001,100) and (101,110), respectively, so every pair has entropy 2 bits. Although §II.B allows “each system may hold any number of qudits”, a candidate CSS code C compresses to one bit per system: if Kᵢ consists of its words supported on i, then dim(prᵢ C/Kᵢ)=S(i)=1, and taking the image of C in these quotients subtracts ∑ᵢ∈ₓ dim Kᵢ from the projection rank on X without changing any cut entropy. This leaves 1+31+155+155+31+1=374 binary subspaces of length five, and maximal entropy on every pair forbids words of weight one or two in both the compressed code and its dual, since such a word would give a stabilizer on that pair. The larger code has at least eight words, whose disjoint radius-one balls would require at least 8×6=48 strings where only 32 exist. The supplied paper does not record this exclusion: Example 1 instead concerns “five parties A, . . . , E and the purifier F” and says “q₂ itself is not the entropy vector of any qubit or qutrit stabilizer state”.",
  "check_next": "Check Osthus [23], especially Chapter 6, directly for the original wording and any prior exclusion of the five-cycle entropy vector; the mathematical obstruction does not depend on the search."
}
