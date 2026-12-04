{
  "action": "team",
  "reason": "A full-chord certificate can rule out every independent refinement of the sharp regular-tetrahedron cover, regardless of the new axes. It also isolates the remaining opportunity for a counterexample: reuse the same projected base on both sides of the midpoint cut.",
  "direction": null,
  "hypothesis": {
    "idea": "In the regular tetrahedron T_b with b=1/√2, take the ball of radius 3/8 centered at (0,0,3/8). Above the interior of the lower half's (y,t)-shadow, its entire x-chord lies in that half. The restricted ball kernel therefore certifies the full triangular base cost b/4. Reflection gives the upper-half certificate.",
    "why": "For 0≤t≤1/2 and |y|≤bt, (t−3/8)²+y²≤(3/8)² by convexity and the endpoint values. The clearance for the chord is b²(1−t)²−[(3/8)²−(t−3/8)²]=(1/2−t)(1−3t/2)≥0. The certificates cannot simply be added: a cylinder meeting both halves pays for its base only once.",
    "compute": "First, formalize the full-chord kernel lemma and the b/4 bound for arbitrary covers of each half. Second, test whether averaging the certificates from the three opposite-edge cuts controls shared cylinders; compute line loads and identify any strict overload. Third, use overloaded lines as candidate axes in a primal search on both halves jointly, charging exact polygon-union area for each shared base and requiring coverage of whole cells."
  }
}
