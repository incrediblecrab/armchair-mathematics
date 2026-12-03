{
  "action": "deepen",
  "reason": "Adjacent length-two omissions remain untested. Unlike commuting omissions, each ordering gives a maximal-parabolic quotient in which the full defect can be computed exactly from one weight orbit.",
  "hypothesis": {
    "idea": "Search every ordered Dynkin edge (i,j) in E6, E7, and E8 for a failure at w=w0 s_i s_j, with K=Des_R(w)=S minus {j}. Test both orientations: the final letter determines the quotient.",
    "why": "Let lambda_j be the j-th fundamental weight and F=W_{S minus {i}} lambda_j. Then b >= s_i s_j exactly when b lambda_j is outside F: parabolic projection preserves this comparison, and a nonidentity minimal K-representative ends in s_j, so it contains the subword s_i s_j exactly when i occurs in its support. Thus for b lambda_j outside F, q_w(w0 b)=2-#{t in T : t b lambda_j lies in F}.",
    "compute": "Enumerate minimal K-representatives by their weights and compute defects using all reflections. Starting at s_i s_j, propagate the presence of a positive witness upward along reversed-interval quotient covers. At each marked zero-defect b, test every reflection t with t b < b, t b itself minimal, and t b >= s_i s_j, including noncovers. If none has positive defect, return x=w0 b, the stored witness, and the complete eligible-neighbor degree list. Cross-check the face formula against direct Bruhat membership in E6 before scaling."
  }
}
