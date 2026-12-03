REPORT:
No counterexample. In \(D_8\), lowering the top from \(w_0a_0\) to \(w_0a_1\) never neutralized the last positive eligible neighbor while retaining a witness. Exactly 388 bases were neutral at both tops. Of these, 368 had no positive witness at either top; the other 20 each had **the same unique positive eligible neighbor before and after**.

Call a base *decisive* if it is neutral but its interval contains a positive witness. The exact counts were:

| Top | Comparable bases | Neutral | Decisive | Decisive with 1 / 2 positive eligible neighbors |
|---|---:|---:|---:|---:|
| \(w_0a_0\) | 150,192 | 708 | 156 | 48 / 108 |
| \(w_0a_1\) | 149,772 | 1,464 | 120 | 120 / 0 |

For an explicit comparison, use signed windows with \(s_1,\ldots,s_7\) adjacent swaps and \(s_8\) swapping and negating the last two coordinates. Take \(x=(-1,-4,-3,-6,5,2,-7,-8)\) and \(z=s_{e_5-e_7}x\). At \(w_0a_0\), the base degree is 51, equal to the top length. The **only** eligible upward products are \(s_{e_5-e_6}x\) of degree 51 and \(z\) of degree 52. At \(w_0a_1\), the base degree and top length are both 50; now \(z\) is the **only** eligible upward product, of degree 51. Thus lowering the top removes the neutral neighbor, not the positive one.

The exhaustive scan covered all 53 elements \(a\) with \(\ell(a)\le6\) and \(D_R(a)=\{2,4,6\}\): 7,858,599 comparable pairs, 77,680 neutral bases, and 3,188 decisive pairs. Degrees counted all 56 reflections; witness existence was propagated by quotient covers, but neighbor eligibility was tested on \(ru\) itself, not its coset projection. **Every decisive pair had a positive eligible cover.** This rules out the proposed mechanism in the tested family and favors the assertion there, without proving it in general.
