REPORT:

**No counterexample.** Nearby flips and guards can eliminate three of the four equality branches, but no tested design eliminated the fourth. This supports Conjecture 1.4 on the tested family, not in general.

| Exact search, with both ordered rims fixed | Result over all \(2^{26}\) exterior guard masks per layout |
|---|---|
| All 1,024 subsets of the ten annular cell diagonals | All four branches survived every mask. Even the most restrictive mask retained seven of the nine exact rim-type pairs. |
| All 794,045 legal simultaneous flip sets on the original triangulated faces | Each layout had a single exterior map that worked for every mask: **53,287,457,914,880** labeled layout–mask pairs. |
| All 66,714 layouts within four sequential flips, allowing interacting flips | Every mask passed. Four layouts at distance four had no single map covering every mask, but two or three maps sufficed. |
| All 682,840 legal retriangulations of the disk with boundary `(0,1,2,3,4,11,17,16,10,9,8,14,13,7,6)` | All **45,824,616,693,760** layout–mask pairs passed. These searches overlap. |

The decisive stress test was to force the last branch. On an ordered rim \((a,x,b,y)\), guarding an exterior ear \((a,x,b)\) forces \(a\ne b\), so the guarded length-two filling requires \(x=y\). Both ears existed in 53,242 disk layouts. Guarding both left **only CC**—\(x=y\) and \(a\ne b\) on each rim—and CC survived every choice of the remaining guards. The search imposed no properness on unguarded faces: a map covered a mask when both rims passed, each selected face was rainbow, and each deficient off-rim vertex had an incident selected face. Giving its guard the missing color supplies three neighbor colors at each corner.

**Reproducible count on a forced-CC example.** Number the rings `0–5`, `6–11`, `12–17` from outside in, with hub `18` and ordered holes `(6,7,13,12)` and `(9,10,16,15)`. In the specified seed, retriangulate the disk above by the following edge replacements:

```text
remove: 0-7  1-7  1-8  2-8  2-9  3-10  4-10  7-8  7-14  10-11  10-17
add:    1-6  2-6  3-6  4-9  4-16  6-9  6-13  8-13  9-13  9-16  11-16
```

Guard all 26 exterior triangles. Add one center adjacent to all four vertices of each hole and guard its four resulting triangles. The exterior word `2312010113231202123` gives rim words `0121` and `3212` and extends by missing colors. On this layout, even the minimum over all masks containing both ear guards was **8,664 labeled exterior maps**, attained by full guarding.

The filled graph has 55 vertices, 156 edges, outer walk `(5,4,3,2,1,0)`, and 102 verified triangular bounded faces. An independent count using the actual open neighborhoods, with no fixed colors or rim constraints, gave **1,392,102,937,752,030,211,473,408 unrestricted valid four-color maps**. The flip-and-guard hypothesis is therefore ruled out for the enumerated layouts.
