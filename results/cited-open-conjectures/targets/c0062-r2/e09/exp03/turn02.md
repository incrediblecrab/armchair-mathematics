REPORT:

**No counterexample occurs in the proposed range.** For both \(r=3,4\) and every \(k\ge61\), all 61 coefficients \(c_j=[t^{D(k)-j}]C_{\lambda\mu}(k)\), \(0\le j\le60\), are strictly positive. In both cases they increase strictly with the offset \(j\).

| \(r\) | \(D(k)\) | Degrees tested at \(k=61\) | \(c_0,c_1,c_2,c_3\) | \(c_{60}\) |
|---|---:|---:|---|---:|
| 3 | \(39k+147\) | 2466–2526 | 1, 29, 434, 4465 | 5303834704314783450597 |
| 4 | \(52k+268\) | 3380–3440 | 1, 39, 779, 10620 | 557994926058873068813636368 |

The exact computation used four-variable Whittaker branching and triangular elimination to obtain \(B_r=t^{5r^2}[W_{\lambda'}(t)]W_{\mu'}(t^{-1})\), applying the shift before truncation. The reciprocal transition itself **does** become negative: its first negative coefficient is \(-3\) at offset 8 for \(r=3\) and at offset 11 for \(r=4\). After hook normalization, those coefficients are respectively **28601746** and **27459068745**.

The result persists for every \(k\ge61\): the shifted Macdonald correction starts at order at least \(k\), and every positive-arm hook numerator is \(1\bmod t^{61}\). Thus throughout the tested range,
\[
c_j=[t^j]\,B_r(t)\frac{(t;t)_{2r}(t;t)_r}{(1-t)^{10r}}.
\]
This rules out these upper offsets as witnesses, not lower degrees or other partition pairs.
