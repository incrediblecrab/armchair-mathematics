{
  "action": "deepen",
  "reason": "The 144 full-support affine D₄ near misses cannot be tested by finite support saturation. Splitting one leaf of the D₄ diagram gives a controlled way to change the sole detector while testing whether a separate positive witness survives.",
  "hypothesis": {
    "idea": "Use the simply laced five-leaf star with center 2 and J′={0,1,3,4,5}. Write an old top as u·0134 with u minimal. Choose a leaf a occurring at least twice in u, replace a nonempty proper subset of its occurrences by 5, and take the new top u′·01345. A first explicit test is 2102452102432102·01345, splitting the first of two occurrences of 3 in the logged near miss.",
    "why": "Identifying 5 with a defines a Coxeter-group homomorphism back to affine D₄. Since u′ maps to the reduced word u of the same length, u′ is reduced; any J′-descent would map to a J-descent of u, so u′ is still minimal. Thus every split gives a valid maximal top of known length. Defect need not be preserved: that is what the test measures.",
    "compute": "Prioritize split tops from the 144 pairs. First test comparable starts obtained by splitting the old minimal start and appending 01345, then other maximal starts at the same length gap. For each y in [x′,w′], compute q(y) as the number of unrestricted upward reflection neighbors below w′ minus ℓ(w′)−ℓ(y). Retain a zero start only if there is an explicit positive witness; then list every upward J′-maximal reflection neighbor and its exact degree, including noncovers."
  }
}
