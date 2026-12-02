{
  "action": "deepen",
  "reason": "Test the rank-five flag inequality in a family where changing a plane in the quotient changes many planes of the matroid at once. This can amplify the competing weights in the two plane averages, and the exact calculation needs only rank-three flag counts.",
  "hypothesis": {
    "idea": "Write F_q^5=K⊕Q with dim K=2 and dim Q=3. Choose a spanning point set X in PG(Q) and y points Y in PG(K). Take the matroid on Y together with every projective point projecting to X. Vary X from a dense subplane to a sparse arc or a near-pencil, independently of y.",
    "why": "The flats admit an exact compression. For a subspace S put D=S∩K and T=proj_Q(S). If T≠0, S is spanned by retained points exactly when X∩PG(T) spans T: differences of lifts over a single point span D. If T=0, D must instead be spanned by Y∩PG(D). Thus quotient incidence and central-line occupancy can be varied separately without enumerating the q⁴ points of the ambient geometry.",
    "compute": "For a fixed upper flat with data (D′,T′) and fixed eligible D⊆D′, T⊆T′, there are q^((dim D′−dim D)dim T) lower flats with data (D,T), by counting graph maps. Use this multiplicity in defining inversion to derive A,B,C and W₁W₃−A W₁₃ in terms of q,y and the point, line and point–line incidence counts of X. Recover the logged PG(4,2) values with X and Y full before testing mixed cases. Prioritize subplanes enlarged by external points and long lines enlarged by points in general position. Test B²−4AC directly, not just the flag inequality; certify any negative value by a second inversion on the explicit matroid."
  }
}
