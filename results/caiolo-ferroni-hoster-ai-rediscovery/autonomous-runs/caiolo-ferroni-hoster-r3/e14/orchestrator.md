{
  "action": "deepen",
  "reason": "The lift searches varied dependencies outside the kernel but retained every kernel point. One final rank-nine search can thin both the kernel and the projection independently, without enumerating the resulting large flat lattices. The evidence so far favors the conjecture, but does not cover this interaction.",
  "hypothesis": {
    "idea": "Take W=F₂⁵ and X=F₂⁴. For spanning point sets A⊆W∖{0} and B⊆X∖{0}, form the binary matroid with columns (a,0) for a∈A and (w,b) for every w∈W, b∈B. Test pairs of spanning restrictions up to GL(W) and GL(X), prioritizing pairs where both restrictions are nonuniform and proper.",
    "why": "Thinning A changes flags that begin inside W, while B controls their extensions outside W. The two effects can be tested together exactly: once a flat meets a full fiber, differences of points in that fiber span its entire intersection with W.",
    "compute": "Keep the flats inside W as actual flats of A. Every other flat has type (s,Y), where s is its kernel-intersection dimension and Y is a nonzero flat span of B. For fixed Y′⊇Y, the number of containing flats of type (s′,Y′) is [5−s choose s′−s]₂·2^((5−s′)(dim Y′−dim Y)): choose the larger kernel intersection, then extend the graph map. The same formula with Y=0 counts mixed extensions of a kernel flat. Use these counts in KH*=T, retaining ordinary inclusion for kernel-to-kernel steps. For any apparent failure, give A and B explicitly, recompute H* by direct kernel inversion, and certify by Sturm that its squarefree part has fewer distinct nonpositive roots than its degree."
  }
}
