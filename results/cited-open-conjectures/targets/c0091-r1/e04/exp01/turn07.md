REPORT:

**No counterexample exists among joins of two individually four-feasible five-terminal caps of order at most 15.** Of the 524,394,759,360 terminal matchings tested, 524,394,759,340 admitted a proper 2-homogeneous colouring with at most four colours. The remaining 20 admitted no such colouring with *any* number of colours. This rules out the hypothesis for the existing cap census; Question 4.1 remains open beyond it.

The census contained 93,487 individually four-feasible caps: respectively 1, 6, 52, 536, 6,370 and 86,522 at orders 5, 7, 9, 11, 13 and 15. I tested all 120 terminal bijections for every unordered pair, including self-pairs. The exact four-colour test was intersection of the caps’ boundary-pattern sets after matching terminals and reversing edge ends, using all 10,376 endpoint-colour patterns modulo palette permutation. **Every matching between two non-pentagon caps admitted four colours.**

All 20 exceptions give **one unlabelled 14-vertex graph**. To rebuild it, take \(K_4\) on \(0,1,2,3\) and subdivide edges \(02,03,12,13,23\) once by \(4,5,6,7,8\), respectively. Add the cycle \(9,10,11,12,13,9\) and join its vertices in that order to \(4,5,6,7,8\). The two caps have 1,658 and 320 four-colour boundary patterns, with zero shared under this matching.

**Independent unrestricted certificate:** Assign vertices in order \(0,1,4,5,2,6,7,3,8,9,10,11,12,13\). At each step try every previously used colour and one fresh colour; reject equal colours on an assigned edge or any fully assigned open neighbourhood not seeing exactly two colours. The surviving partial-colouring counts, from depth 0 through 14, are
\[
1,1,1,2,3,9,23,49,152,130,289,491,376,61,\mathbf{0}.
\]
Thus the sole obstruction destroys colourability rather than forcing a fifth colour.
