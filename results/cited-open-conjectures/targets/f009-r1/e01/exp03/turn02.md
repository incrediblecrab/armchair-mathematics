REPORT:

**No counterexample exists in the specified \(S_3\) family.** The 36 distinct middle-layer orbits give 36 single choices and 630 unordered pairs. Of these, 16 singles and 378 pairs pass the face test. After deduplication, there are **466 distinct hulls, 266 face-valid, and all 266 have effective \(\varphi[t]\)**. This exhausts the proposed parameter range, not Corollary 7.10 in general.

The pair of seeds \((w,j)=((-2,-1),0),((-1,-2),0)\) simultaneously attains the minimum of **every** irreducible multiplicity in each degree across the 266 valid hulls. Its exact results are:

| Degree \(i\) | \((\varphi_i(1),\varphi_i(s),\varphi_i(r))\) | Multiplicities (trivial, sign, standard) |
|---:|---:|---:|
| 0 | \((1,1,1)\) | \((1,0,0)\) |
| 1 | \((25,3,4)\) | \((7,4,7)\) |
| 2 | \((109,5,4)\) | \((22,17,35)\) |
| 3 | \((51,3,3)\) | \((11,8,16)\) |
| 4 | \((0,0,0)\) | \((0,0,0)\) |

The cutoff is exact. The identity trace has degree at most four, as does the rotation trace \((1+t+t^2)h^*_{P_r}(t)\). For the transposition, half-integrality of the fixed polygon implies that \((1+t)\varphi[t](s)=(1-t^2)^3\sum_{m\ge0}|mP_s\cap M|t^m\) has degree at most five. Direct counting gave \(\varphi_5(s)=0\) for every valid hull, forcing the entire remaining tail to vanish.

The face test used integer supporting hyperplanes and facet intersections. It saved **7,240 fixed lattice-point witnesses**, one per face-orbit representative of dimension greater than one across the valid hulls, in `/tmp/s3_face_witnesses_mvnvanug.jsonl.gz`. Every rejected hull had a two- or three-dimensional face with an order-two stabilizer and no fixed lattice point.

The proposed square obstruction is genuine: the face restriction \((1+X)(a+bY)\) is singular at \((-1,-a/b)\). But even the smallest multiplicity in the decisive degrees is **8**, not negative. In this family the obstruction detects the gap in the hypersurface argument, not a failure of effectivity.
