REPORT:

**No counterexample exists at \((k,n)=(3,10)\).** Every minimally strongly 3-connected simple digraph on 10 vertices has a vertex of indegree and outdegree 3. The four profiles are exhaustive up to arc reversal under the cited Mader bounds, and all 272 SAT instances had checked UNSAT proofs.

| \((p,q,\ell,h)\) | Heavy-forest isomorphism classes proved UNSAT | Labeled heavy forests covered |
|---|---:|---:|
| \((4,6,3,9)\) | 45 / 45 | 221,184 |
| \((5,5,3,8)\) | 97 / 97 | 515,625 |
| \((5,5,3,9)\) | 65 / 65 | 390,625 |
| \((5,5,4,9)\) | 65 / 65 | 390,625 |

For each heavy forest, the encoding enforced the degree classes and arc counts and considered all \(45(2^8-2)=11{,}430\) ordered cuts after deleting two vertices. Every cut required a crossing arc, and every heavy arc required a cut on which it was the **sole** crossing, with witness disjointness as in Lemma 2.1. Every other arc is critical by degree. No matching restriction was imposed on the four light arcs.

The generator (`search.py`), DIMACS instances (`*.cnf.gz`), unit-propagation-checked proofs (`*.rup.gz`), and SHA-256 manifests (`*.ok`) were retained in `/home/runner/work/_temp/w/cut310-nezxc9z_/`.
