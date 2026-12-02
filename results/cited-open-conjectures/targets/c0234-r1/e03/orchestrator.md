{
  "action": "deepen",
  "reason": "At n=9 (k=13,14), a three-edge subdivision appears to reduce the matching equations to one triangle equation. It gives an explicit candidate for every allowed field except F_5, leaving just one small finite search.",
  "hypothesis": {
    "idea": "Set (a_1,a_2,a_3)=(t,t,s), with s=−t(t+2)/(1+2t). Use the nine cyclic weights obtained by concatenating (a_i,1,−1−a_{i+1}) for i=1,2,3, with indices modulo 3.",
    "why": "In the continuant recurrence f_{j+1}=z f_j+w_{j−1}f_{j−1}, eliminating the two interior vertices of each triple predicts the coarse recurrence g_{i+1}=z³g_i+E_{i−1}g_{i−1}, where E_i=−a_i(1+a_{i+1}). Thus the cyclic transfer trace should be the triangle polynomial evaluated at z³. The choice of s makes ΣE_i=−(2t+t²+(1+2t)s)=0, giving P_w=z⁹. All weights are nonzero if t(t−1)(t+1)(t+2)(1+2t)≠0. Such a t exists for q>5 by root count and for q=4 by taking t=ω.",
    "compute": "Verify the transfer-trace identity and, independently, convert the weights to increments and replay (1) symbolically at k=14. For F_5, normalize the first weight to 1 and test all 4⁸ remaining profiles; replay any hit. If none hits, use unrestricted zero-edge path matching at depths 9 and 8. Report an exact 18-circuit certificate for each covered field; a failed profile search is not a girth obstruction."
  }
}
