{
  "action": "deepen",
  "reason": "8278 is the first open dimension. Two vanishing differences together force equal numbers of ones in each pair of reflected quarters, a stronger pruning condition than the known whole-half balance. It applies without assuming reflection symmetry.",
  "hypothesis": {
    "idea": "Test whether the two exact quarter balances, combined with the 4133 and 4129 joins, exclude every nonconstant profile at n=8278.",
    "why": "Let q=2069, p=4139=2q+1, and let A_i count ones on [iq,(i+1)q−1] for i=0,1,2,3. Both orders 4q−1 and 2p−1 exceed the candidate degree bound 8274. Lucas reduction of the first difference row at start zero gives A_0−3A_1+3A_2−A_3≡0 mod q. The second gives equal half-counts modulo p, hence exactly since both halves contain a forced zero. The known zeros at iq, iq+1, iq+2 align those halves with the quarter blocks, so A_0+A_1=A_2+A_3. Thus 4(A_0−A_3)≡0 mod q; since each quarter contains a zero, |A_0−A_3|<q. Consequently A_0=A_3 and A_1=A_2 exactly.",
    "compute": "Join the forced zeros with the four shifted rows modulo 4133 and 4129. Branch on the surviving reflection pairs, tracking the two quarter-count differences separately and pruning whenever the remaining pairs cannot restore either to zero. Check each nonconstant survivor with exact integer M_0 through M_3; if all vanish, output its support and first nonzero moment. If every branch fails, report only the exclusion at 8278."
  }
}
