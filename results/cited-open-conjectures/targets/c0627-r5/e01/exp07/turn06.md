REPORT:

**No counterexample. At \(q=4,\ k=r=11\), the entire proposed family is ruled out:** all \(\binom{35}{24}=417{,}225{,}900\) supports give a 77-term sequence containing a 44-term zero sum using **none** of the five low terms. The exhaustive computation enforced zero off a two-coordinate separator, then matched attainable lengths summing to 44 with opposite residues modulo 4 on the separator.

For a reproducible example, the smallest indexed \(N_{44}(S)\) among the 125 supports tested by exact counting was **101,166,918,754,947**. Its suffix masks, with the least significant bit denoting \(e_1\), were `1,2,3,4,8,16,32,48,64,80,96,112,128,160,192,224,256,320,384,448,512,640,768,896`. A witness is directly checkable: omit masks `4` and `8` and take two copies of each remaining type. Those 22 masks have XOR zero, so doubling gives suffix sum zero modulo 4; the first-coordinate sum is 44.

At ranks \(17,23,29,35,47\), respectively, **all \(80,48,32,20,16\) tested supports** likewise admitted a \(4r\)-term zero sum without low terms. A separate exhaustive local check found that any 14 types from six consecutive full buckets admit a 24-term zero sum, whereas exactly 15,607 of the 13-type supports do not. This local result did not certify all supports at higher ranks. The width-three hypothesis therefore looks unpromising, but the computations do not settle Conjecture 1.1.
