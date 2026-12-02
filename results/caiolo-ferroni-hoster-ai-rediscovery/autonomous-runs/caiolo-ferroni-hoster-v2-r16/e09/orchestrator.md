{
  "action": "deepen",
  "reason": "At rank five, a counterexample requires a specific failure of a flag-Möbius inequality. Testing that inequality targets all rank-five matroids and identifies which rank-three flats drive a possible failure.",
  "hypothesis": {
    "idea": "Let W_S sum, over flat chains with internal ranks S, the product of absolute Möbius numbers of consecutive intervals, including both endpoints. Put A=W_empty. Test whether W_1 W_3 ≥ A W_{13} for every rank-five geometric lattice.",
    "why": "Writing G(t)=A+Bt+Ct² and b_i=W_i−A, flag expansion gives B=b_1+b_2+b_3 and C=W_{13}−W_1−W_3+A. Thus B²−4AC=(b_1−b_3)²+b_2(2b_1+2b_3+b_2)+4(W_1W_3−A W_{13}). The b_i are nonnegative flag h-numbers. The proposed inequality suffices without requiring a common separator.",
    "compute": "Verify the identities against incidence inversion. Compare W_1/A with W_{13}/W_3: the latter is the weighted mean of W_1([0,F])/|μ(0,F)| over rank-three flats F, with weights |μ(0,F)μ(F,1)|. Test nested dependencies using P=T_3(U_{2,a}⊕U_{2,b}), Q=T_4(P⊕U_{2,c}), M=T_5(Q⊕U_{2,d}), where T is truncation; also mix Q with a dense PG(3,q) branch in the final truncation. Vary branch sizes independently. If the inequality fails, optimize the full discriminant near that regime; report a counterexample only with explicit parameters and an exact negative discriminant from the defining inversion."
  }
}
