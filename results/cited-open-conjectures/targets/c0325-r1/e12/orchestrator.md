{
  "action": "deepen",
  "reason": "Target the smaller open 20-plane case, (1,8,11). Fixing the eight red points and one blue anchor forces every other blue point into a finite set of explicit intersections. This avoids guessing a full incidence cover before testing realizability.",
  "hypothesis": {
    "idea": "No real all-unsafe configuration of type (1,8,11) survives the following anchor construction.",
    "why": "Let S be the red secants not through p. Each has exactly one blue owner, and unsafety puts every blue on at least one member of S. If |S|<11 this is impossible. If |S|>11, choose a blue anchor u owning two secants, so u is their intersection. If |S|=11, allow u to vary on one secant. Every other blue v lies on a red secant L not through u. The line uv contains either p or a red point r, so v is exactly L∩up or L∩ur.",
    "compute": "Enumerate red incidence types with marked p and the admissible anchors. For each, seek ten distinct candidate intersections completing u: every red secant in S must be owned exactly once, no p-line may mix colors, every blue pair's line must contain exactly one point of {p}∪R, and every red must lie on a blue secant. Branch on exact determinant conditions over the real red realization space; a failed coordinate sample does not exclude a type. For any survivor, give exact coordinates, verify niceness on all flats, and test every three-wall base against [2][9][12], checking joins wherever the histogram matches."
  }
}
