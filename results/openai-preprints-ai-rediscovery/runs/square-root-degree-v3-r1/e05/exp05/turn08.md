REPORT:

**The signed-mask LP is feasible for `0xe0ecea7f01a8c8f8`.** There is a uniform law on 16 atoms using four maximal Fourier masks, and no law on three maximal masks suffices. For this gate the sharp weighted inequality is
\[
\left(\sum_i\widehat f(\{i\})r_i\right)^2\le \tfrac34 M(r).
\]
Neither `answer_P` nor `answer_notP` is proved.

**Explicit certificate.** In bit order \(0,\ldots,5\), let \(a=(1,1,1,-1,-1,1)\). Exact Walsh summation gives \(\widehat f(\{i\})=a_i/4\). Choose uniformly from these four supported triples:
\[
7=\{0,1,2\},\quad 25=\{0,3,4\},\quad
44=\{2,3,5\},\quad 50=\{1,4,5\}.
\]
On the chosen triple start with \(v_i=a_i\), setting \(v_i=0\) outside it. Choose uniformly among four actions: flip no sign, or flip exactly one of the three signs.

Each coordinate occurs in two triples, so its inclusion probability is \(q_i=1/2\). Conditional on inclusion its mean is \(a_i/2\); hence \(\mathbb E v_i=a_i/4\), as required. For distinct \(i,j\) in the chosen triple, exactly two of the four actions reverse their sign product. Otherwise the product is zero. Thus every cross moment vanishes.

**Sharpness.** Averaging the costs of the four triples gives \(\frac12\sum_i r_i^2\le M(r)\). Cauchy–Schwarz then gives
\[
\left(\tfrac14\sum_i a_i r_i\right)^2
\le \tfrac6{16}\sum_i r_i^2\le\tfrac34 M(r).
\]
Taking \(r=a\) gives equality: the squared gain is \(9/4\), and \(M(a)=3\) because the largest supported masks are triples.

**Minimum number of masks.** For an atom on any of the ten maximal triples, put \(z=\sum_i a_i v_i\). Its possible values are \(-3,-1,1,3\), so \((z-1)(z-3)\ge0\). The prescribed moments give \(\mathbb Ez=3/2\) and \(\mathbb Ez^2=3\), hence the nonnegative product has expectation zero. This leaves only four sign patterns per mask, those with \(z=1\) or \(3\). Turn 7 checked by exact rational rank that the target is outside the affine span for all 10 single-mask choices, all 45 pairs, and all 120 triples of masks. The explicit law attains four. This proves minimality of the **mask count**, not the atom count.

**Lean results.** Turn 5 compiled `SignedMask.Law.projected`, `SignedMask.Law.toMix`, `SignedMask.Six.law`, and the conditional theorem below. Turn 6 compiled `SignedMask.Six.sharp_weighted` and `SignedMask.Six.sharp_attained`. The proof texts are in those blocks; neither uses `sorry`.

```lean
theorem sufficient
    (h : ∀ n (g : Cube (Fin n) → ℝ), IsBoolean g →
      ∃ k : ℕ, Nonempty (Law (Fin k) g)) : P := by
  refine ⟨1, ?_⟩
  intro n g hg
  obtain ⟨k, ⟨L⟩⟩ := h n g hg
  simpa only [one_mul] using supportMix_singletonSum_le_sqrt_degree L.toMix
```

The known query-tree obstruction therefore does **not** obstruct signed-mask certificates. The unresolved step is the hypothesis `h`: this construction uses a particular four-triple cover and does not establish a law for an arbitrary Boolean gate.
