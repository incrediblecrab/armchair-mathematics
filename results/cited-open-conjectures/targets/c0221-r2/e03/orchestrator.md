{
  "action": "deepen",
  "reason": "A single classical rank calculation can cover infinitely many residue choices. With a small second-row degree, changing the residues often changes the deformation coefficients without changing the classical matrix. This tests whether the repeated residues in the completed searches concealed a rank jump.",
  "hypothesis": {
    "idea": "Four distinct column residues may obstruct a lift in second-row degree b=2 or 3. Test both sides of the cutoff r_j<b, starting with G(11,4), residues (0,1,4,9) and (3,4,7,9), at K=4,5.",
    "why": "For m≥b, index divided-power monomials by column totals r_j+mk_j and second-row exponents v_j, with |k|=K and |v|=b. Feasibility is exactly k_j>0 or v_j≤r_j in each column. Thus the classical matrix depends on the residues only through min(r_j,b), while its deformation distinguishes even residues above the cutoff.",
    "compute": "In bidegree (Σr_j+mK−b,b), stack orders (ms−h,h) for 1≤s≤K and 0≤h≤b. Output row (a,u) has entry 1+q(r_j+ma_j) in input column (a+s e_j,u+h e_j). Compute the exact classical rank R once per cutoff profile. Screen admissible residue choices at q=1 modulo 65537; certify any jump by giving the parameters, row and column indices, and nonzero determinant residue of an (R+1)-minor. If screens agree, test the symbolic first-order pairing between the left and right classical kernels across the whole profile; a vanishing pairing alone does not establish a lift."
  }
}
