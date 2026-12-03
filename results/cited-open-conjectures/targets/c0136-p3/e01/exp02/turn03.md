REPORT:

**No counterexample occurs in the two-distinguished-mark family at the specified parameters.** Among all 1,088 admissible completions, the maximum reduced-denominator exponent was exactly \(p=\lfloor 2g/(p-1)\rfloor\) for each of the five \((p,g)\) pairs. Thus these integrals attain the conjectured exponent but never exceed it. This excludes the proposed family, not a counterexample elsewhere in \(D_g\).

| \((p,g)\) | Completions | Maximum exponent | Number attaining it | Extra marks of one maximizer | Reduced integral |
|---|---:|---:|---:|---|---|
| \((5,10)\) | 7 | 5 | 2 | \(\tau_2^3\tau_3\) | `10405977474607597/108182018772172800000` |
| \((5,11)\) | 22 | 5 | 6 | \(\tau_2^3\tau_6\) | `3853601762820455111/38080070607804825600000` |
| \((7,21)\) | 135 | 7 | 4 | \(\tau_3^5\tau_5\) | `62240290287940194030220544548941200865857/19255304207573412640200858991381582366900224000000` |
| \((7,22)\) | 297 | 7 | 12 | \(\tau_3^5\tau_8\) | `329627370185487712242438905713848231843437389/63831333448105862902265847556429945546274242560000000` |
| \((7,23)\) | 627 | 7 | 13 | \(\tau_3^4\tau_4^2\tau_7\) | `2546506136580083214388540613355260154320869131649/275350850168299800754872283576756627846673203200000000` |

Each row includes the two fixed marks \(\tau_{12}^2\) for \(p=5\) or \(\tau_{24}^2\) for \(p=7\), in addition to the marks shown. The specifically proposed candidate had **no factor of 7** in its reduced denominator:
\[
\left\langle\tau_{24}^2\tau_2^{14}\right\rangle_{21}
=\frac{1605645351614493116918905870740253102628071}
{338809674125503378374940164096000000}.
\]

The enumeration is exhaustive because the dimension constraint gives \(\sum_i(d_i-1)=3g-3\). Removing the two fixed marks leaves weight \(3g-p^2\), and every partition of that weight gives exactly one completion up to permutation. I evaluated each by memoized DVV (1-22) on the smallest exponent, counting repeated marks with their labelled multiplicities, and reduced the fraction before taking the denominator valuation. All 420 two-point seed values were also checked against DVV.
