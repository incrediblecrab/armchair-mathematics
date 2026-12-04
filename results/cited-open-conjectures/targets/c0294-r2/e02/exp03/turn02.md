REPORT:
All 1,024 reversal settings had a 3-balanced cycle on the **same 15-vertex set**: the union of the horizontal lines \(y=0,1,2\). This was the first union tested in every setting. No setting survived to unrestricted subset DP.

For each setting, the computation verified \(d^+(v)=d^-(v)=10\) at all 25 vertices. Each cycle used 15 distinct vertices, three per class \(x\). Every arc, including the closing arc, was independently checked by recovering its slope and intercept from its endpoints.

For example, take mask 438, where bit \(2m\) reverses slope \(m\) at intercepts \(0,1\), and bit \(2m+1\) reverses it at intercepts \(2,3,4\). One verified cycle, writing `xy` for \((x,y)\), is:
`00 → 10 → 01 → 11 → 20 → 12 → 02 → 31 → 40 → 21 → 42 → 30 → 41 → 32 → 22 → 00`.

The proposed obstruction is ruled out for this ten-bit family at \((c,r,k)=(5,5,3)\). The computation does not settle Conjecture 1.2 in general.
