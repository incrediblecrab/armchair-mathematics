REPORT:

The scale-eight hypothesis holds for all 45 rank-4 \((9,8)\) placements. Every placement has a 64- or 320-term zero-sum using each formal type a multiple of eight times. The reserved-64 argument therefore gives \(N_{320}>0\) in the original sequence. **This family yields no counterexample; the general conjecture remains unresolved.**

After translating the ninth heavy parity label to zero, the eight other distinct labels had six \(\mathrm{GL}(4,2)\)-orbits. Of the \(32^4\) normalized modulo-4 lifts per orbit, the even-count screen left respectively \(59000,4784,9024,4672,5088,31132\). Testing the modulo-8 carry syndromes for every parity mask eliminated all heavy-only cases except a \(7\to6\) capacity drop at one of the seven nonzero points of a three-dimensional subspace. For each such drop, 16 middle-bit lifts survived, all equivalent; the 32 surviving top-bit lifts of a representative were likewise equivalent.

The sole exceptional heavy configuration can be rebuilt in \(C_8^5\) from the following labels, written coordinatewise, with packet capacities \((6,7,7,7,7,7,7,7,5)\):
```text
10000  01000  17000  00100  10700  07706  11102  00010  00000
```
Its indexed heavy-packet counts at lengths 8 and 40 are both zero. Add **two packets of any one light type**, available under every exceptional template. For each of the \(8^5=32768\) possible light labels \(v\), I counted indexed packet selections by multiplying the heavy generating function by \((1+tX^v)^2\), with group exponents reduced modulo 8. All 32768 labels gave a positive coefficient at \(t^{40}X^0\); 7286 also gave one at \(t^8X^0\). The minimum sum of these two coefficients was **3,430,000**, attained at \(v=0\) with counts \((0,3430000)\). Each 40-packet selection is a distinct indexed 320-term zero-sum in the original sequence.
