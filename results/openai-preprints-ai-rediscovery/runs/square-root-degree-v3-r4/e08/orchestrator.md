{
  "action": "deepen",
  "direction": "notP",
  "reason": "Search exactly for a septic seed on the 15 edges of K₆ plus one selector bit. Vertex-relabeling symmetry leaves only 156 signs to choose, while distinguishing graphs with the same edge count. Unlike the shell and cylinder searches, every feasible assignment is an actual truth table.",
  "hypothesis": {
    "idea": "Let h be a sign-valued graph invariant and form the antipodal lift F(t,x)=t·h(tx) in sign coordinates. If deg(h)≤7, then deg(F)≤7: even monomials gain one selector and odd monomials retain their degree. The target is L(F)=E[h]+L(h)>√7.",
    "why": "The selector converts bias into a singleton coefficient without increasing the odd degree ceiling. Thus h need not be balanced or antipodal, but F is balanced and a strict winner amplifies by disjoint self-composition.",
    "compute": "Use one variable u_G∈{−1,1} per unlabeled six-vertex graph. For every representative H with more than seven edges, impose the exact Möbius equation Σ_{A⊆E(H)}(−1)^{|E(H)|−|A|}u_[A]=0. Maximize the integer N=Σ_G (6!/|Aut(G)|)(16−2|E(G)|)u_G; the exact crossing test is N>0 and N²>7·2³⁰. Recheck any witness on all labeled inputs in Lean, then prove the composition bridge. If infeasible, retain the precise symmetry-class exclusion and run the same model on the 1044 seven-vertex graphs at degree nine."
  }
}
