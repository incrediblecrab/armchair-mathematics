{
  "action": "deepen",
  "reason": "At (5,6), every AP₆-free blue graph has an exact four-pointer representation. At 90 blue edges the two pointer families must overlap in exactly four cells; at 89 they overlap in at most five. This gives a new way to exhaust both remaining budgets without enumerating six-sets.",
  "hypothesis": {
    "idea": "No 25-vertex pointer assignment at either budget meets every five-set with a blue edge. Excluding both would certify R_ord(K₅,AP₆)=25 rather than 26.",
    "why": "Let m_j be the minimum blue row in column j and d_i the minimum blue column in row i. Let u_i=max{f: if is blue and m_f<i}, and v_j=max{c: cj is blue and d_c<j}, using i and 0 as empty maxima. A blue ij is the central edge of an AP₆ exactly when u_i>j and v_j>i: the witnesses give the traversal a,f,i,j,c,d with a<i<c<d<j<f. Thus every blue ij equals one of four pointers: i=m_j, j=d_i, j=u_i, or i=v_j. Indeed, if neither minimum selects it, then j≤u_i and i≤v_j, and at least one must be equality. Conversely, every nonempty pointer selects a blue edge.",
    "compute": "Encode blue edges as the union of the four pointer arrays, enforce their exact extrema, and forbid the central-edge condition on every selected cell. Require an internal blue edge in every five-set. Start at 90: (m,u) and (d,v) each select 47 distinct cells by tightness of the outer and inner peeling bounds, so require exactly four shared cells. Then test 89, allowing 46 or 47 cells per family and at most five shared. Split each budget by the position of a degree-six vertex and the established edge counts in its 18 red neighbours. Require checked UNSAT proofs for every branch; decode any SAT result and check all five- and six-sets directly."
  }
}
