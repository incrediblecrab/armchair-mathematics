{
  "action": "deepen",
  "reason": "Both targeted searches used squarefree targets. A single argument about two ternary lattices could settle every squareful target, including the family 22s² built from the known miss at 22.",
  "hypothesis": {
    "idea": "Every t=20n+2 divisible by a prime square is represented by L with norm u²+v²+25w². Write t=p²m; necessarily p is odd and p≠5. Try to prove that either L represents m or a p-neighbor of L does. In the latter case, multiplying the representing vector by p puts it in L.",
    "why": "Legendre’s three-square theorem represents m because m≡2 mod 4. In F₅³, look for a line of nonzero square norm perpendicular to that vector. Such lines have just two signed-permutation orbits, represented by (0,0,1) and (1,1,2). Their orthogonal congruence planes define index-five lattices L and M. If L has a p-neighbor isometric to M for every p∤10, this removes the entire squareful regime, not just a finite sample.",
    "compute": "Enumerate the lines in F₅³ to verify perpendicular-line coverage for m≡2,3 mod 5. Prove L and M exhaust the genus using the index-five unimodular overlattice. Then determine the two-class p-neighbor matrix: its row sum is p+1, so a nonconstant eigenvalue strictly below p+1 forces an edge between the classes. Justify a 2√p bound via the weight-two correspondence, explicitly ruling out a spinor-character eigenvalue before using it. If an edge is absent, that is not a counterexample: test the resulting admissible targets by factoring every residual t−25w² for 0≤w≤⌊√t/5⌋."
  }
}
