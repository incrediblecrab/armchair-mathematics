REPORT:

**No counterexample occurs in any finite binary path-gluing of the tested disks.** This rules out the hypothesis for arbitrarily deep joins from these seeds, not just for the individual joins examined. Conjecture 1.4 remains unresolved in general.

The seeds came from 3,674 quadrilateral disk cores on 4–10 vertices, with any subset of bounded faces stellated. The computation covered **52,413,284 markings**, counted by core, using 654,437 maximal markings. For a fixed set of touched vertices, it sufficed to mark every face contained in that set: a witness with rainbow marked faces extends to any sparser marking touching the same vertices by giving each retained center its face’s missing color.

The exact closure certificate was a basis of **14 profiles**. Each retained the boundary chords, capped degrees, and jointly attainable lower bounds on the four open-neighborhood color sets. The final recheck tested 733 legal oriented joins; 11 more were rejected because both disks contained chord \(ac\). Every legal output contained a basis profile with the same chords and degree caps, and every basis profile had a state satisfying all four boundary vertices simultaneously. Since joining is monotone under state inclusion, this certifies every finite iteration.

**Local incompatibility was real but did not imply failure.** Take two copies of the disk with faces \(abd,bcd\), rename \(d\) to \(e\) in the second, and glue along \(a-b-c\). Each child has 24 valid labeled colorings. The resulting wheel has **96** valid labeled colorings, **zero** of which restrict to valid colorings on both children. One witness is \((a,d,c,e,b)=(0,0,1,2,3)\). Requiring both branches to pass before unioning their neighbor-color sets would therefore reject a colorable disk.
