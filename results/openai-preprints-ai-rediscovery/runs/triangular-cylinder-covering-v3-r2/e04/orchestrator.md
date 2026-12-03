{
  "action": "synth",
  "reason": "The voxel test sheet and the tetrahedron diameter formula combine to handle an arbitrary third axis alongside two opposite-edge axes, without regularity or a prescribed third direction. This gives a benchmark for testing whether planar sections suffice for every spanning triple.",
  "direction": "bound",
  "hypothesis": {
    "idea": "For a tetrahedron K and three unit axes, optimize the section inequalities area(S) ≤ Σᵢ area(Bᵢ)/|n_S·uᵢ| over planar sections S transverse to the axes. Test whether their joint lower bound reaches A_min(K)/2 even when no single section does.",
    "why": "Write K as p+t w+x a+y b with |x|≤1−t and |y|≤t, where a,b are opposite half-edges and w joins their midpoints. Each sheet x=σy+k(t−1/2), σ=±1, k=±2, has (y,t)-parameter area 1/2. Its projected area along a unit vector u=ξa+ηb+τw is |det(a,b,w)|·|ξ−ση−kτ|/2. For the two edge axes the last absolute factor is at least 2/diam(K) on every sheet. For any third axis, choose signs attaining |ξ|+|η|+2|τ|≥2/diam(K), by the triangle inequality. Thus the same sheet projects to at least A_min(K)/2 along all three axes.",
    "compute": "Formalize the sheet bound first. For unrestricted triples, normalize the diameter to one and optimize over actual triangle and quadrilateral sections, using the three base areas as LP variables. Seek either a uniform section certificate or an exact triple and area vector defeating every section inequality; the latter would rule out this method, not disprove P."
  }
}
