REPORT:

**No Singer-line counterexample was found.** For all three tested orders, the unrestricted maximum equals the size of the family of all supersets of one fixed line.

| \(q\) | \(B\) | Distinct nonempty witness masks | Exact maximum \(\lvert\mathcal F\rvert\) | Density |
|---:|---|---:|---:|---:|
| 3 | \(\{0,1,3,9\}\bmod 13\) | 703 | 512 | \(1/16\) |
| 4 | \(\{0,1,4,14,16\}\bmod 21\) | 25,236 | 65,536 | \(1/32\) |
| 5 | \(\{0,1,3,8,12,18\}\bmod 31\) | 1,565,749 | 33,554,432 | \(1/64\) |

**Exact upper certificates.** In point order \(0,\ldots,v-1\), where \(v=q^2+q+1\), the binary-vector labels \(c_i\) are encoded as integers:

```text
q=3: 12,3,8,4,2,10,11,9,6,14,5,1,7
q=4: 9,14,21,7,23,18,12,1,30,31,20,5,26,6,11,29,13,3,15,28,16
q=5: 27,32,19,42,9,7,23,18,50,40,63,51,36,30,26,8,44,2,1,3,13,46,52,4,35,34,25,60,48,53,37
```

To verify, set \(H_a=\{i:\operatorname{popcount}(a\mathbin{\&}c_i)\text{ is odd}\}\). For every \(1\le a<2^{q+1}\) and every translate \(B+t\), the computation checked that \(H_a\cap(B+t)\ne\varnothing\): all **195, 651, and 1,953** checks passed, respectively.

Including \(H_0=\varnothing\), the \(H_a\) form a subgroup of size \(2^{q+1}\) under symmetric difference. Two distinct point sets in the same coset therefore differ somewhere on *every* translate, so their intersection contains none. A valid family has at most one member per coset, giving \(\lvert\mathcal F\rvert\le 2^{v-q-1}=2^{q^2}\). All supersets of \(B\) attain that bound.

Thus the proposed search is ruled out for \(q=3,4,5\), not merely unsuccessful at finding a larger clique. The supplied pair-count bound also rules out a strict winner for \(q\ge7\), since \(2q(q+1)<2^q\) there. These results support the conjectured density for Singer lines; they do not settle it for arbitrary \(B\).
