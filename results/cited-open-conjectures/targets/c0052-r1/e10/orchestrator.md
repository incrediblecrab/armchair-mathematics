{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The unresolved lower contribution for double insertion has a simple differential form that suggests a stronger, independently testable invariant: each anchor zero lies where the preceding row bends toward zero.",
  "hypothesis": {
    "idea": "Set f_j(θ)=(sin θ cos θ)^β cos^{2(n−j)}θ P_j(−tan²θ) on 0<θ<π/2. Test whether f_{i−1}''/f_{i−1}≤0 at every zero of f_i for every reachable adjacent pair.",
    "why": "Put L=2(n−i+1+β), the y,z-degree of the preceding row. The part of B₂ that raises the x-exponent by two acts on that row as (L+(z∂_y+y∂_z)²)/2. At (y,z)=(ι sin θ,cos θ), with ι²=−1, this becomes (L−∂²_θ)/2. Thus the proposed curvature sign makes the lower contribution have the same sign as f_{i−1} at each anchor; adjacent-row interlacing then gives the required negative residue.",
    "compute": "Use s=cos(2θ) to test the curvature signs by exact polynomial remainders at isolated anchor roots, starting with all small compositions. If the stronger sign survives, seek an insertion proof by locating the anchors between consecutive inflection points. If it fails, retain the smallest witness and test the sharp threshold f_{i−1}''/f_{i−1}<L there. A curvature failure is not a counterexample: certify the actual successor row by Sturm before claiming one."
  }
}
