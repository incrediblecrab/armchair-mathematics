REPORT:

**The hypothesis holds at \(n=8281\): \(\Delta(8281)\le 3\).** No nonconstant Boolean profile has \(M_0=M_1=M_2=M_3=0\) in this dimension. This supports the conjecture but does not settle it for all \(n\).

After normalizing \(F(0)=0\) by complementation, I reproduced the zero seed on \([0,27]\), \([4127,4154]\), and \([8254,8281]\). For each prime \(s\), I joined binary assignments using the four columns entries \((-1)^{k-u}\binom{8278}{k-u}\bmod s\), \(u=0,1,2,3\), retaining every labeled match. Reflected bits were not assumed equal.

| Successive moduli | Surviving labeled partial assignments |
|---|---:|
| \(8243\to8237\) | \(1\to1\), both empty |
| \(3989\to7963\) | \(83\to1\) |
| \(3889\to7759\to7757\) | \(1393\to2\to1\) |
| \(6917\to6911\) | \(547\to1\) |

After the join at \(3307\), the sole surviving assignment on \([0,1667]\cup[3307,4974]\cup[6614,8281]\) was zero. Thus every occupied folded index lies in **\([1668,3306]\)**, excluding the entire proposed band \(3310\)–\(4140\).

For a nonempty support, take its largest folded index \(t\), reflect so \(F(t)=1\), and set \(a=8281-2t\). The cubic \(P(x)=(x+a)(x^2-(a+4)^2)\), evaluated at \(x=8281-2k\), kills the reflected leading term. Only distance \(j=1\) and even distances \(j\ge4\) can oppose the leading term. Even allowing **both** bits at every opposing distance, their total magnitude relative to the leading term is at most
\[
\frac b2+\frac{b^4}{(1-b^2)^2}<\frac{73}{75}<1,\qquad
b=\frac{t}{8282-t}\left(1+\frac3a\right)
\le\frac{345477}{519059}<\frac23.
\]
As an integer-arithmetic check, at \(t=3306\) the exact binomial sum gave \(\lfloor10^9\,\mathrm{opposing}/\mathrm{leading}\rfloor=956575862\). The cubic pairing therefore cannot vanish, whereas four zero moments would force it to vanish.
