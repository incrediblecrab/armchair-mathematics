REPORT:

**No counterexample at \((k,\ell)=(4,9)\).** Using the checked endpoint exclusions from the supplied research log, the exhaustive anchor search gives \(R_{\mathrm{ord}}(\mathrm{MC}_4,\mathrm{AP}_9)=28\), exactly the conjectured value.

The degree-16 anchor is unavoidable. In an inclusion-minimal red avoiding colouring on 28 vertices, seven peelings require at least 210 red edges, so the red degree sum is at least 420. The log’s normalized endpoint bound gives \(d_R(28)\le14\). If every other degree were at most 15, the sum would be at most \(27\cdot15+14=419\).

At the first degree-16 vertex, the two blue 8-cliques and their perfect red matching leave 1,430 possible source/sink words. Of 22,880 word/cut pairs, only 326 avoided a forced blue \(\mathrm{AP}_9\). These gave 354 linear anchor placements and 3,375 individually feasible outsider slot/arc choices. The search did **not** fix a particular matching or assume it was the only set of red edges between the cliques. Checked refutations covered every surviving branch, including all 92 nonempty cases in the final partition by anchor position and eighth-neighbour position. The last five required 404,456 checked reverse-unit-propagation additions; no timeout was counted as a refutation.

For the lower bound, direct subset enumeration independently verified the supplied 194-red-edge colouring on 27 vertices: **0 red \(\mathrm{MC}_4\)** among 17,550 four-sets and **0 blue \(\mathrm{AP}_9\)** among 4,686,825 nine-sets, using the prescribed path order \(1,9,2,8,3,7,4,6,5\). Thus the anchor hypothesis settles this parameter pair in favour of the formula, not the general conjecture.
