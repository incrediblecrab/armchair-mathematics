REPORT:
Every diamond-capped tree in the tested family admits a proper 2-homogeneous colouring with at most four colours. The hypothesis is dead as a source of counterexamples; this does not settle Question 4.1 for other cubic graphs.

The exact computation covered all 36 block templates up to symmetry, including cuts that share a vertex. In the boundary order `(port0, port1, exterior0, exterior1)`, number the patterns `0011, 0012, 0110, 0112, 0120, 0122, 0123` by bits 0 through 6. The leaves produced exactly three `(4-colour mask, 16-colour mask)` pairs: `(3,3)` for \(K_4\), `(124,124)` for Petersen, and `(127,127)` for \(K_{3,3}\). Applying every unary and binary template to these pairs in both interface orientations produced **no new pair**, so this is a fixed point for trees of arbitrary depth.

The only Petersen-root pairs were `(124,124)` and `(127,127)`. Both four-colour masks contain bit 5, the pattern `0122`. It closes the diamond explicitly: give both diamond ports colour 2 and its two adjacent internal vertices colours 0 and 1. Each diamond vertex then sees exactly two colours, and the root ports receive their prescribed exterior colour 2.
