{
  "action": "synth",
  "reason": "Two individually colorable planar graphs can obstruct each other if they force incompatible color overlaps on a shared pair of vertices. Unlike the heptagonal seam search, this needs only one exact interval per graph. The earlier interval exclusion covered one tile family, not the weighted icosahedral examples.",
  "hypothesis": {
    "idea": "At k=2 or 3, deleting a private path from a near-tight subdivision may expose a cofacial terminal pair whose feasible overlap interval is narrower than its path distances predict. A second disk may force the overlap into the missing range.",
    "why": "Normalize the palette to mass 2k+1 with mass k at each vertex. For two terminals, their overlap determines their entire joint color law. Thus two disks glued at those terminals admit a target fractional coloring exactly when their overlap intervals intersect. Cofacial terminals make the gluing planar.",
    "compute": "Start with the weighted icosahedral benchmark and its priced perturbations, deleting each positive-dual-weight path in turn and marking its endpoints. Compute the exact minimum and maximum overlap by rational terminal-mask LP. Let d0,d1 be the shortest even and odd terminal-walk lengths, using infinity if absent. Flag intervals strictly narrower than [max(0,k-d0/2), min(k,(d1-1)/2)]. Match flagged disks against all computed intervals and single paths: disks A,B preserve odd girth exactly when min(d0(A)+d1(B),d1(A)+d0(B)) >= 2k+3. For a disjoint eligible pair, reconstruct the glued graph and certify kW>(2k+1)A with rational vertex weights and exact maximum independent weight A."
  }
}
