{
  "action": "deepen",
  "direction": "P",
  "reason": "Minimize vertex count, then arc count, so the marked-cycle conclusions still apply. Arc minimality gives a constraint for every subset of an outneighborhood, not just for single-vertex deletions.",
  "hypothesis": {
    "idea": "Write Γ(T) for the union of the outneighborhoods of vertices in T. For every v, F=N₁(v) is inclusion-minimal with |F∪Γ(F)|<2|F|.",
    "why": "For proper T⊊F, retain only the arcs from v to T and leave all other arcs unchanged. No other vertex can become good: its first neighborhood is unchanged and its second neighborhood can only shrink. Thus v must become good. Its new second neighborhood is exactly Γ(T)\\T, so |T∪Γ(T)|≥2|T|.",
    "compute": "Formalize the subset inequality, then use Hall's theorem: every proper T⊊F can assign two distinct representatives to each u∈T from {u}∪N₁(u), with no representative reused, but F cannot. Apply this to F\\{x} for a marked arc v→x. Since x is redundant as an intermediate, all but one slot in F∪Γ(F) must be used. Track that unmatched slot by alternating paths and test whether the resulting constraints exclude a shortest marked cycle."
  }
}
