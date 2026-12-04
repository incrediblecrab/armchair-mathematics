{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the searches at N=57 still have a cutoff on q. Two distinct four-hit subsets can use the same rank-one elliptic curve. Together they can give a finite list of slopes even when neither subset alone gives a bound.",
  "hypothesis": {
    "idea": "Target surviving 13-index patterns containing distinct four-subsets A and B related by a rational Möbius map L taking B to A. Keep pairs for which L lifts to a rational isomorphism of the square covers y²=∏(t−i) and the common elliptic curve E has rank one.",
    "why": "A realization gives points P,P′ on E with t(P′)=L(t(P)). Choose a branch point as origin and write P=mG+T, P′=nG+T′ for a generator G and torsion points T,T′. The heights of t and L(t) differ by a bounded amount, and h(t(P)) differs from 2ĥ(P) by a bounded amount. Thus |m²−n²| has a computable bound. Unequal squares bound both multipliers; equal squares force P′=±P+U for torsion U.",
    "compute": "At N=57, group four-subsets by cross-ratio, verify the square twist, and prioritize pairs occurring in the most surviving patterns. For the leading pair, certify rank, generator, torsion and explicit height bounds; enumerate the unequal-square cases. For each U and sign, solve t(±P+U)=L(t(P)), checking poles separately. This cannot be an identity because A and B are distinct branch sets. Test every resulting slope t=−a/q against all required indices and report exact exclusions or an explicit winning progression."
  }
}
