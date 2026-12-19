{
  "action": "deepen",
  "reason": "At p=19 only (r,s)=(3,3),(3,4),(3,5),(3,6),(4,3) remain. A quotient-first search can charge each exterior direction exactly once across all plane pairs, then use the same accounting to constrain the lifts.",
  "hypothesis": {
    "idea": "Every surviving quotient configuration either exceeds the 19-direction budget or forces incompatible axial coordinates.",
    "why": "Let m(u) be the number of points above quotient point u, with m(0)=r. Each used quotient direction w costs at least L(w)=max_{v−u parallel to w}(m(u)+m(v)−1), over distinct occupied u,v, by Cauchy–Davenport. Thus 1+ΣL(w)≤19 is necessary. Moreover, if a plane through the axis costs exactly r nonaxis directions, every off-axis point (b,c) in it has the same slope set (b−A)/c. Taking means shows that (b−mean(A))/c is constant: all those points lie on one line through the axial mean.",
    "compute": "Enumerate weighted quotient supports up to GL(2,19), fixing three occupied rays projectively and one nonzero level by scaling. Prune as soon as 1+ΣL(w)>19. For each survivor allocate integer costs k(w)≥L(w) with Σk(w)≤18. Fix a representative z_w for each ray. For every chord above v−u=t z_w, its lifted slope is (b_v−b_u)/t; impose at most k(w) distinct values jointly over all such chords, with distinct heights within each fiber. When k(w)=1 these are linear equalities. Enforce the axial-mean constraint on tight planes. Report survivor counts by (r,s); certify any witness directly by a nonzero affine-frame determinant and its complete normalized difference set."
  }
}
