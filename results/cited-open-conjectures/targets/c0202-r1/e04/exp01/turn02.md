REPORT:
**No nonexempt counterexample occurs in the three tails.** The exhaustive search checked all 4,622,861 consecutive pairs from \(E=01^{n-1}\) through \(1^n\), inclusive. Every displayed distance above one followed a proper power of a primitive odd-weight word.

| \(n\) | Consecutive pairs | Displayed distance 1 | Exempt pairs at distance \(>1\) | Nonexempt failures |
|---:|---:|---:|---:|---:|
| 48 | 699,251 | 699,055 | 196 | 0 |
| 50 | 1,342,183 | 1,342,179 | 4 | 0 |
| 52 | 2,581,427 | 2,581,110 | 317 | 0 |

All 517 exceptional pairs had **minimum rotational distance equal to their displayed distance**. Thus none was merely an artifact of the chosen representatives.

The enumeration is exact: any necklace with zeros on both position parities has a cyclic gap of evenly many ones between successive zeros. Starting at the first of those zeros gives rank below \(E\). The remaining necklaces are precisely the lifts, up to rotation. If \(p_i\) is the \(i\)th half-word prefix parity, the lifted rank digits are \((1-p_i,p_i)\), so decreasing maximum half-word rank gives increasing first-occurrence rank. The enumeration checked the half-necklace counts against Burnside’s formula and found no duplicate maxima.

These tails are therefore **ruled out** as sources of a counterexample. The computation does not cover the transition into \(E\), the earlier parts of these lists, or any prime length.
