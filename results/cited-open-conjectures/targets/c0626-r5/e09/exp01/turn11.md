REPORT:

**Every remaining rank-five \((10,8)\) placement forces a 320-term zero-sum.** This closes the last tier of the twelve-type search, not the general conjecture. The homogeneous-packet screen alone is insufficient: an explicit length-635 sequence below has neither an 8- nor a 40-packet zero-sum and has no 64-term zero-sum at all.

The computation covered 61 marked heavy parity templates. Testing the full modulo-4 capacities implements the intersection of all eight demotion screens: a witness of length 4 or 20 cannot use three packets from each of eight high types, so it survives at least one demotion. There were 5,714 heavy-only avoiding lifts, 2,322 admitting one light, and 614 admitting both lights jointly. Lifting the larger one-light set modulo 8 left 22 heavy lifts. Across the 244 minimal capacity boxes, the joint test left **116 assignments** after canonicalizing the order of the light losses. All 116 came from two heavy configurations; in both, the lights matched the two distinct medium residues modulo 8.

Restoring the actual multiplicities eliminated both configurations. For each configuration and fixed ordered matching, the only avoiding profiles had two packet losses (4 boxes, 671,264 multiplicity vectors) or three losses (40 boxes, 480 vectors). With two losses, one matched medium-light pair always had at least ten unused terms, enough for a mixed eight, and the 39-packet sumset was all \(8^5=32{,}768\) residues. With three losses, four unused terms of each type were available. The 39-packet sumset missed exactly one residue, and for at least one matched pair **all 32 possible carries** of its four-plus-four packet could be canceled. Thus the mixed packet and 39 disjoint homogeneous packets give 320 terms.

**Explicit obstruction to homogeneous screening.** In \(C_{64}^5\), put \(u=e_4\). Take the labels, in order,
\[
(0,e_1,e_2,e_3,u,e_5,u-e_1,u-e_2,u-e_3,u-e_5,e_5+8e_3,u-e_5-8e_3)
\]
with multiplicities \((54,63,63,63,63,47,63,63,63,47,23,23)\). Exact binomial-weighted enumeration gave \(F(64,0)=0\) and
```text
F(320,0) = 152687887331081112188404470663338375368610351129734677553781534449202817090519612354485889585624615552265878518115675266078110407346822984718882919309771042165821932040340
```
A directly checkable 320-term witness uses counts \((47,59,0,0,63,0,59,0,48,22,22,0)\). Its integer sum is \((0,0,128,192,0)\), zero modulo 64.
