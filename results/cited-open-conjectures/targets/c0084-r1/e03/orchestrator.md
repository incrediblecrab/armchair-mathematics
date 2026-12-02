{
  "action": "deepen",
  "reason": "Test codimension-one tops at the interior nodes of E8. For \(w=w_0s_i\), only \(s_i\) can be a positive simple detector: every other simple left move of the dual start preserves defect. This targets the obstruction seen in the near misses, and all zero-defect starts can be generated without scanning E8.",
  "hypothesis": {
    "idea": "Take w=w₀sᵢ, first at nodes i of largest highest-root coefficient. Test J=P's simple generators and then omit one additional generator, where P=W_{S−{sᵢ}}. Prioritize dual starts u=w₀x with sᵢu>u: at these starts no upward simple move can detect positivity.",
    "why": "For u outside P, the exact formula is q_w(w₀u)=1−|{r∈T : ru∈P}|: multiplication by w₀ reverses order, and elements not above sᵢ are exactly P. The subtracted count is 0 or 1, since a reflection taking uωᵢ back to the fundamental weight ωᵢ must have root parallel to their nonzero difference. Thus defect depends only on uP and is invariant under left moves in P.",
    "compute": "Enumerate the distinct cosets rP≠P for reflections r. For each minimal coset representative a, generate u=ah with h ranging over the minimal right W_J-coset representatives in P. These are exactly the admissible zero-defect starts. For each, test every reflection neighbor v=tu<u outside P that is right J-minimal; discard u if any such v has defect 1. Only for survivors search [sᵢ,u] for a defect-1 witness b. Return x=w₀u, z=w₀b and the full maximal-neighbor degree list if found."
  }
}
