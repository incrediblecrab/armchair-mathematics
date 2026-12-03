REPORT:

**The biased quartic target is impossible on 14 inputs.** Turn 7 compiled `QuarticBridge.no_biased14` without `sorry`: no Boolean function of Fourier degree at most four has both mean \(1/2\) and singleton sum \(7/4\) on 14 inputs. The proof does not assume the singleton coefficients are positive or equal. This also excludes every smaller arity: adding ignored inputs preserves the existing Fourier coefficients, and every coefficient involving an ignored input vanishes by averaging over that input. **Neither `answer_P` nor `answer_notP` is proved.**

The contradiction uses only four Hamming layers. Write \(a_S=8\widehat f(S)\). The compiled `QuarticBridge.model` proves that these are integers, vanish above level four, and synthesize to \(8f\). Thus \(\sum_S a_S^2=64\) by Parseval. Let \(u,v,w\) be the sums of \(a_S\) on levels two, three, and four; the first two level sums are \(4,14\). A mask of size \(d\) contributes \([y^k](1-y)^d(1+y)^{14-d}\) times its coefficient to the sum of \(8f\) on layer \(k\). That layer sum lies between \(\pm8\binom{14}{k}\). The upper bounds at \(k=0,14,5\) and the lower bound at \(k=12\) give, respectively,
\[
u+v+w\le-10,\quad u-v+w\le18,\quad
22u-88v-38w\le0,\quad -43u+25v-11w\le182.
\]
Put \(p=u+w\). Eliminating \(u\) from the last two inequalities gives \(47v+67p\ge-390\). Combining this with \(p\le-10-v\) gives \(v\le-14\); combining it with \(p\le18+v\) gives \(v\ge-14\). Substitution forces \((u,v,w)=(-18,-14,22)\). Since \(a_S^2\ge |a_S|\) for integers, the squared norm is at least \(4^2+14+18+14+22=84\), contradicting \(64\).

The exact negative-layer filter independently found just one candidate,
\[
N(y)=(1+y)^{10}(3y-9y^2+10y^3),
\]
with those same level totals. The Lean proof uses the layer inequalities directly and does not rely on the enumeration. Its final theorem, with the supporting lemmas in Turn 7, was:

```lean
theorem no_biased14 (f : Cube ι → ℝ) (hn : Fintype.card ι = 14)
    (hb : IsBoolean f) (hd : fourierDegree f ≤ 4)
    (hm : fourierCoeff f ∅ = 1 / 2) (hL : singletonSum f = 7 / 4) : False := by
  classical
  obtain ⟨a, ha, hdeg, hbool⟩ := model f hb hd
  have hz := ha ∅
  rw [hm] at hz
  norm_num at hz
  have hzero : a ∅ = 4 := by exact_mod_cast hz
  have h0 : Biased14.level a 0 = 4 := by
    simpa [Biased14.level, Finset.card_eq_zero] using hzero
  have he : ((∑ i : ι, a {i} : ℤ) : ℝ) = 8 * singletonSum f := by
    simp only [singletonSum, Int.cast_sum, ha, Finset.mul_sum]
  rw [hL] at he
  norm_num at he
  have h1 : Biased14.level a 1 = 14 := by
    rw [Biased14.level_one]
    exact_mod_cast he
  exact Biased14.rejection a hn hdeg h0 h1 hbool
```
