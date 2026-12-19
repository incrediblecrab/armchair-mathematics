REPORT: The Singer-line hypothesis is ruled out for \(q=3,4,5\). The **unrestricted** maximum equals the canonical size in all three cases; none gives a counterexample.

Write \(v=q^2+q+1\) and \(L_i=B+i\pmod v\). The attaining family is all sets containing \(L_0\). Its clique consists of every union of lines containing \(L_0\), so **line index 0** witnesses every pair.

| \(q\) | \(B\) | Unions in clique | \(w(L_0)\) | \(w(L_0\cup L_1)\) | Total weight = exact maximum |
|---:|---|---:|---:|---:|---:|
| 3 | \(\{0,1,3,9\}\) | 197 | 172 | 13 | 512 |
| 4 | \(\{0,1,4,14,16\}\) | 6,296 | 26,073 | 955 | 65,536 |
| 5 | \(\{0,1,3,8,12,18\}\) | 360,907 | 16,249,926 | 319,071 | 33,554,432 |

**Exact upper-bound certificates.** The following are binary row masks in hexadecimal, with point \(i\) at bit \(i\). For each order, every nonempty XOR of the listed rows was checked against every \(L_i\): all 15 XORs hit all 13 lines, all 31 hit all 21 lines, and all 63 hit all 31 lines, respectively.

```text
q=3: cc9 b7 15ab 1e92
q=4: 5cb97 b972e 1cb972 db6db 1b6db6
q=5: 401cdbd9 40abb33a 6bd5d1ec 668e05c4 31689ae0 505e3474
```

Thus no nonempty XOR is zero, and the row span has size \(2^{q+1}\). Two distinct sets in the same coset differ at some point of **every** line, so their intersection cannot contain any \(L_i\). A translate-intersecting family therefore takes at most one set per coset, giving the sharp bound \(2^{v-(q+1)}\). This settles the three tested cases, not the general conjecture.
