REPORT:
No counterexample exists in the specified family. All **5,375 labeled modified cores** passed for every subset of bounded faces: **5,056,652,902,400 core–marking pairs**, with no boundary colors fixed.

| Modified sectors | Cores | Bounded faces per core | Cores with one coloring covering every marking |
|---:|---:|---:|---:|
| 1 | 50 | 26 | 49 |
| 2 | 825 | 28 | 806 |
| 3 | 4,500 | 30 | 4,466 |

For the remaining **54 cores**, covers of 2–15 colorings sufficed; these sizes are not claimed minimal. Each coloring covered exactly the markings in which every marked face was rainbow and every vertex deficient on its **open neighborhood** touched a mark. SAT found no uncovered marking on any core.

One two-coloring certificate illustrates why deleting edge 3–7 does not suffice. Replace faces `237 357 345` in the first sector and `378 367` in the third, leaving the middle sector unchanged. Label \(h=0\), label \((x_i,y_i,z_i,b_i,d_i)\) consecutively from \(5i+1\) for \(i=0,1,2\), and label the new centers 16 and 18. In ascending order of present labels, use `131012030312020333` if a marked face touches vertex 3: every face is rainbow and only vertex 3 is deficient. Otherwise use `131012030312020330`: every vertex meets its demand, and the only nonrainbow faces are \((2,3,18)\) and \((3,4,18)\), both unmarked. In either case, give each tip the missing fourth color.

This exhausts the patch hypothesis and supports Conjecture 1.4 on this family, not in general.
