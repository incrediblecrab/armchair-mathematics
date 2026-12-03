Verifier confirmed a counterexample.

CONSTRUCTION:
Take k=4. From the identity in S_15, swap positions i and i+1 for each index i in R^3 R^- (7,8) L^3 L^-, read left to right. Here R=(9,11,13,10,12,14,8), L=(2,4,6,1,3,5,7), and B^- means B without its last index. The result is w=(15,14,6,5,4,3,1,2,7,13,12,11,10,9,8). Delete the ninth entry, 7, and standardise to get w'=(14,13,6,5,4,3,1,2,12,11,10,9,8,7).

VERIFIER:
VERDICT:
{"refutes":true,"reason":"Weak 4-booleanness is not closed under deleting one entry and standardising, so it is not a classical pattern avoidance condition.","certificate":"Let R=(9,11,13,10,12,14,8), L=(2,4,6,1,3,5,7), and let B^- omit the last index of B. Applying R^3 R^- (7,8) L^3 L^- as adjacent position swaps from the identity gives w=(15,14,6,5,4,3,1,2,7,13,12,11,10,9,8). Each of s_1 through s_14 occurs exactly four times. The word is reduced: its length is 56, equal to inv(w)=14+13+14+15. Deleting the ninth entry, 7, removes exactly the inversions (15,7) and (14,7). The standardised pattern w'=(14,13,6,5,4,3,1,2,12,11,10,9,8,7) therefore has 54 inversions. Every reduced word for w' has length 54, but its 13 generators used at most four times each permit only 52 letters."}

