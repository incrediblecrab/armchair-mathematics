{
  "action": "deepen",
  "reason": "The seed search missed unknown affine classes. At n=9, an exact projection identity gives a necessary condition on every counterexample, so the next search can target exceptional line profiles without assuming symmetry or choosing seeds.",
  "hypothesis": {
    "idea": "Every nine-sum-free 17-set has a primitive projection with score at most 6077. Classify those profiles and test whether any can coexist with the scores required in the other eleven directions.",
    "why": "Let T=binom(17,9)=24310. For each of the 12 primitive linear forms u up to unit scaling, let P_u and Q_u count nine-subsets whose projected sum vanishes modulo 9 and modulo 3, respectively. If N counts actual zero sums, then 81N=sum_u(9P_u-2Q_u)-3T. Indeed, a zero vector contributes 84 to the sum; a nonzero vector in 3G contributes 9·3-2·12=3; and a primitive vector contributes 9·1-2·3=3. Thus N=0 forces at least one integer score 9P_u-2Q_u to be at most floor(3T/12)=6077.",
    "compute": "Enumerate nine-bin profiles h with 0<=h_j<=9 and sum h_j=17, up to translation and unit scaling. Compute P and Q from the z^9 X^0 coefficients of the product of (1+zX^j)^{h_j}, reducing X exponents modulo 9 and 3. Fix a retained profile of score <=6077 as the horizontal projection, starting with those having the fewest point realizations. Branch on point membership; prune whenever the minimum scores over profiles still compatible with the twelve directions sum to more than 3T. For any survivor, output its 17 coordinates and independently compute the nine-point zero-sum coefficient in C_9². If the search is partial, report exactly which profile classes were exhausted."
  }
}
