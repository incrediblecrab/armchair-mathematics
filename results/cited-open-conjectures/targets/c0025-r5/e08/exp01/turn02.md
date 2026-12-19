REPORT:
Neither action is a counterexample. Both exact derangement proportions exceed **\(1/2\)**, not just \(89/325\). This rules out the proposed hypothesis without settling Question 2.24 in general.

| Coset action | Degree | \(G\)-classes meeting \(H\) | Fixed-point proportion \(F\) | Derangement proportion \(\delta=1-F\) | Derangements \(D\) | \(325D-89\lvert G\rvert\) |
|---|---:|---:|---:|---:|---:|---:|
| \(\Omega^+_8(2)/A_9\) | 960 | 17 | \(11122487/24883200\) | \(13760713/24883200\) | 96,324,991 | \(+15,803,388,475\) |
| \(\Omega^-_{10}(2)/A_{12}\) | 104,448 | 41 | \(116954303489/324875059200\) | \(207920755711/324875059200\) | 16,009,898,189,747 | \(+2,976,848,130,970,175\) |

**How the classes were counted.** On each specified binary module, take the set \(E=\{e_i+e_j:i<j\}\), using images in the quotient for \(n=12\). The polar pairing detects whether two distinct edges share an endpoint, so the stars recover the \(n\) coordinate labels. Since \(E\) spans, its stabilizer in the full orthogonal group is exactly \(S_n\), and its stabilizer in \(\Omega\) is \(A_n\). The computation enumerated the translates of \(E\), reaching the full coset degree in each case. Every transporter of odd Dickson invariant was corrected by a coordinate transposition stabilizing \(E\), so the fusion test used **\(\Omega\)-conjugacy**.

For each \(A_n\)-class representative \(a\) and each \(A_n\)-class \(B\), the computation counted cosets \(Ht\) with \(tat^{-1}\in B\). A positive count certifies fusion and equals \(\lvert C_G(a)\rvert/\lvert C_H(b)\rvert\) for \(b\in B\). Thus each distinct hit class contributes exactly \(1/\lvert C_G(a)\rvert\) to \(F\).

**Certificate: cycle type : \(\lvert C_G(a)\rvert\).** Fixed coordinates are omitted; `1` denotes the identity. A type is represented by cycles on consecutive coordinates. `±` counts **two distinct** \(G\)-classes, represented by that permutation and its conjugate by a coordinate transposition. An equality counts only **one** class.

```text
Ω⁺₈(2) / A₉
1 : 174182400       3 : 77760          2² : 46080        5 : 300
2·4 : 192           3² : 648           2²·3 : 288        7 : 7
2⁴ : 3072           2·6 : 24           (3·5)+ = (3·5)- : 15
4² : 64             2²·5 : 20          2·3·4 : 24
3³ : 1944           9± : 27
```

```text
Ω⁻₁₀(2) / A₁₂
1 : 25015379558400  3 : 522547200      2² : 371589120    5 : 100800
2·4 : 92160         3² : 466560        2²·3 : 138240     7 : 420
2⁴ : 1179648        2·6 : 576          3·5 : 900         4² = 2²·4² : 6144
2²·5 : 480          2·3·4 : 576        3³ : 23328        9 : 81
2³·4 : 6144         2²·3² : 1728       2·8 = 4·8 : 64    3·7 : 21
4·6 : 48            5² : 900           2⁴·3 : 9216       2²·7 : 28
2·3·6 : 288         2·4·5 : 40         3²·5 : 90         3·4² : 192
11± : 33            2⁶ : 35389440      2³·6 : 3456       2²·3·5 : 60
2·3²·4 : 144        2·10 : 60          3⁴ : 233280       (3·9)± : 162
(5·7)± : 35         6² : 864
```
