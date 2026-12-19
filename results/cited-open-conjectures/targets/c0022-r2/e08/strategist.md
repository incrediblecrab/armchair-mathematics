[
  {
    "idea": "Test the underlying graphs of Conder’s chiral orientably regular maps of genus 2–101 and valency 5–12, excluding the PSL(2,p) rotation groups already targeted.",
    "why": "Map symmetry makes every vertex equivalent without requiring distant pairs to be equivalent. Surface identifications can therefore change the last two inward neighbor counts, and distance-regularity can be checked from one root rather than assumed.",
    "compute": "Take vertex-rotation orbits on darts as vertices and dart reversals as edges. Reject loops and parallel edges. One BFS checks diameter and constancy of inward and outward counts on every layer. For each new array with d≥5, isolate the second-largest root θ₁ of its layer matrix, compute u_i by (7), and set S_i=(1−u_i)/(1−u₁). Each map has at most 8,400 darts.",
    "progress_signal": "For each d/2<i<d−1 compute both margins i²S_e−e²S_i, e=d−1,d. Two strictly positive margins for the same i, together with the map identifier, array and isolated root, certify a counterexample. A tie does not."
  },
  {
    "idea": "Look in quaternary Lee graphs whose generators are Teichmüller lifts selected by a quadratic trace condition.",
    "why": "These are exponent-four translation graphs, not binary linear Golay extensions. The trace condition restricts the available directions, while their additive orders remain four; the resulting layer counts need not follow binary Hamming weights.",
    "compute": "For m=3,5 take F=GF(2^m), R=GR(4,m), and let [x] be the Teichmüller lift. For a,b in F and ε=0,1 take U={x:Tr_F/F₂(x³+a x⁵+b x)=ε}. In Z₄×R use steps ±(1,[x]) for x in U. Test the component of zero by one BFS; translation makes this a full regularity check. There are 2,176 parameter choices and at most 4,096 vertices per graph.",
    "progress_signal": "Keep new distance-regular arrays with d≥5 and first look for T_h>T_{h+2}, where T_i=i²/S_i and d/2<h≤d−2. This necessary signal is not a win: require both endpoint margins above and retain (m,a,b,ε) in an explicit field basis."
  },
  {
    "idea": "Test bipartite incidence graphs of polynomial curves in the finite Heisenberg group, varying the central coordinate while keeping the first two layers fixed.",
    "why": "For odd p, (t−u,t²−u²) determines the ordered pair (t,u) when t≠u. Thus every candidate has c₂=1 on both sides. Changing the central coordinate can alter collisions of longer paths without introducing 4-cycles.",
    "compute": "Use H=F_p³ with (x,y,z)(u,v,w)=(x+u,y+v,z+w+xv). Join (g,0) to (g s_t,1), where s_t=(t,t²,a t³+b t⁴). Sweep p=5,7,11,13,17 and all a,b in F_p. Left translation is transitive on each part: BFS from (1_H,0) and (1_H,1), requiring identical constant layer counts and connectedness. The largest graph has 9,826 vertices.",
    "progress_signal": "For every regular survivor of diameter at least five, record the exact largest interior T_i/max(T_{d−1},T_d). A value above one gives the explicit witness (p,a,b,i); a value at most one excludes that survivor regardless of how sharply its last layer counts change."
  }
]
