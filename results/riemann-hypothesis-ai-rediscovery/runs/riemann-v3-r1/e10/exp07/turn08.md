REPORT:

Neither `answer_P` nor `answer_notP` was proved. The **excision identity for actual ζ contours** compiled in Lean without `sorry`. The numerical test also certified a ζ contour with two zeros, but both were on the critical line: excising one left a positive semidefinite matrix of rank one, and excising both left the zero matrix.

**What the test detects.** Write \(a_1=2+iT,\ a_2=2+i(T+1)\), \(u(p)_j=(a_j-p)^{-1}\), and \(p^\#=1-\bar p\). The kernel matrix at \(p\) is \(u(p)u(p^\#)^*\), since \(\overline{a_k-p^\#}=\bar a_k-1+p\). Thus a critical-line zero of multiplicity \(m\) contributes \(m\,u(p)u(p)^*\), which has nonnegative quadratic form for every complex test vector.

In contrast, an isolated reflected pair of simple zeros \(p\ne q=p^\#\) contributes
\[
[\,u(p)\ \ u(q)\,]\begin{pmatrix}0&1\\1&0\end{pmatrix}[\,u(p)\ \ u(q)\,]^* .
\]
Its determinant is strictly negative: it is \(-|\det[\,u(p)\ \ u(q)\,]|^2\), and the numerator of the two-column Cauchy determinant is \((a_1-a_2)(q-p)\ne0\). For the prescribed **toy pair** \(p=3/4+iT,\ q=1/4+iT\), Lean verified exactly
\[
\det M=-\frac{16384}{3264625},\qquad
(3,-3+2i)^*M(3,-3+2i)=-\frac{6528}{93275}.
\]
This checks detection and normalization, not that the toy points are ζ zeros.

**Actual ζ packet.** Put \(c=\tfrac12+iT,\ T=1783/16\). The following are external integer-interval certificates from turn 7, not Lean theorems. Counts include multiplicity.

| Disk center | Radius | Certified boundary arcs | Lower bound for \(2^{20}|\zeta|\) on boundary | Zero count |
|---|---:|---:|---:|---:|
| \(c\) | \(31/64\) | 68 | 280 | 2 |
| \(c-13i/32\) | \(1/256\) | 16 | 91 | 1 |
| \(c+7i/16\) | \(1/256\) | 16 | 430 | 1 |

The certificate used Euler–Maclaurin at \(N=128\), through \(B_{16}\). On \(|s-c|\le1/2\), one has \(\Re s\ge0\) and \(|s+j|\le128\) for \(0\le j<16\). The periodic Bernoulli bound \(2\zeta(16)/(2\pi)^{16}<4/6^{16}\) therefore bounds the absolute integral remainder by
\[
\frac4{6^{16}}128^{16}\int_{128}^{\infty}x^{-16}\,dx
=\frac{4\cdot128}{15\cdot6^{16}}.
\]
For \(1\le n\le128\), expanding \(n^{-s}\) around \(c\) to degree 30 costs at most \(27\cdot3^{31}/31!\) per term, since \(|(s-c)\log n|<3\) and \(|n^{-c}|\le1\). The computation used outward-rounded dyadic intervals with denominator \(2^{112}\). It enclosed logarithms by the 48-term \(2\operatorname{atanh}\) series with reduced argument at most \(1/3\), and exponentials by scaling by \(1/1024\), bounding the degree-32 Taylor remainder by \(3/33!\), then squaring ten times.

Each counterclockwise quarter-circle was parametrized by a rotation of \((1-t^2+2it)/(1+t^2)\), \(0\le t\le1\). Subdivision continued until the **entire** ζ image of each arc lay in a certified open coordinate half-plane. Adjacent half-planes contain the same endpoint image, so their axis directions lift with increments of at most one quarter-turn. Within each half-plane the argument stays within a quarter-turn of that lifted axis; hence the total lifted rotation gives the winding number. The disks avoid the pole, so the argument principle gives the counts in the table.

The inner disks are disjoint, contained in the outer disk, and invariant under \(p\mapsto p^\#\). Reflection and conjugation preserve ζ zeros in this strip. Each inner disk has count one, so its unique zero is simple and fixed by reflection. The two zeros exhaust the outer count. Interval evaluation of their Cauchy columns then gave
\[
166296\le 2^{24}\det M_{\rm outer}\le208333,\qquad
1933255\le 2^{24}v^*M_{\rm lower\ hole\ excised}v\le2175918
\]
for \(v=(3,-3+2i)\). The one-hole determinant is **exactly zero**, not an unresolved numerical sign: only one column outer product remains.

**Lean result and replay.** Turn 1 contains the full compiled toy certificate. Turn 6 is the complete compiled source for the disk identity and negative-form criterion, including all their helpers; it does not depend on declarations from earlier experimental turns. Turn 4 additionally contains the compiled small-circle formula `packet_zeta_local_circle`. No separate axiom audit was performed. The two main declarations from turn 6 are reproduced below.

The proof of the identity factors ζ locally as \((z-p)^m g(z)\) with \(g(p)\ne0\), so its logarithmic derivative has principal part \(m/(z-p)\). Compactness and isolation make the disk's zero set finite. Subtracting all principal parts leaves a function analytic on a neighborhood of each point of the closed disk. Cauchy's theorem kills that regular part, and Cauchy's formula integrates each weighted principal part to \(mW(p)\) after normalization. Applying this identity to each inner disk and **subtracting** its integral removes its zero with its full multiplicity; no simplicity assumption is needed in the Lean theorem.

```lean
theorem packet_excised_zeta_disk {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hleft : ∀ z ∈ closedBall c R, z.re < 1)
    (hb : ∀ z ∈ sphere c R, riemannZeta z ≠ 0)
    (J : Finset ℂ) (d : ℂ → ℂ) (r : ℂ → ℝ)
    (hsub : ∀ p ∈ J, closedBall (d p) (r p) ⊆ closedBall c R)
    (hp : ∀ p ∈ J, p ∈ ball (d p) (r p) ∧ riemannZeta p = 0)
    (hu : ∀ p ∈ J, ∀ z ∈ closedBall (d p) (r p), riemannZeta z = 0 → z = p) :
    ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ z ∈ closedBall c R ∧ riemannZeta z = 0 ∧ z ∉ J) ∧
      ∀ W : ℂ → ℂ, AnalyticOnNhd ℂ W (closedBall c R) →
        packetCircle W c R - ∑ p ∈ J, packetCircle W (d p) (r p) =
          ∑ p ∈ S, (packetMultiplicity p : ℂ) * W p := by
  classical
  obtain ⟨A, hA⟩ := packet_finite_zeros (isCompact_closedBall c R) hleft
  have hi (z : ℂ) (hz : z ∈ A) : z ∈ ball c R := by
    obtain ⟨hmem, hzero⟩ := (hA z).mp hz
    exact mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hmem)
      (fun he => hb z (mem_sphere.mpr he) hzero))
  have hJA : J ⊆ A := by
    intro p h
    obtain ⟨hp', hz⟩ := hp p h
    exact (hA p).mpr ⟨hsub p h (ball_subset_closedBall hp'), hz⟩
  refine ⟨A \ J, fun z => ?_, fun W hW => ?_⟩
  · rw [Finset.mem_sdiff, hA, and_assoc]
  · have outer := packet_zeta_disk_sum hR A hleft hi
        (fun z hz hnot hzero => hnot ((hA z).mpr ⟨hz, hzero⟩)) hW
    have inner (p : ℂ) (h : p ∈ J) :
        packetCircle W (d p) (r p) = (packetMultiplicity p : ℂ) * W p := by
      have hin := (hp p h).1
      have hr : 0 < r p := dist_nonneg.trans_lt (mem_ball.mp hin)
      have hk : ∀ z ∈ ({p} : Finset ℂ), z ∈ ball (d p) (r p) := by
        intro z hz
        simpa only [Finset.mem_singleton.mp hz] using hin
      have he := packet_zeta_disk_sum hr ({p} : Finset ℂ)
        (fun z hz => hleft z (hsub p h hz)) hk
        (fun z hz hnot hzero => hnot (Finset.mem_singleton.mpr (hu p h z hz hzero)))
        (fun z hz => hW z (hsub p h hz))
      simpa only [Finset.sum_singleton] using he
    rw [outer, Finset.sum_congr rfl inner]
    exact (eq_sub_of_add_eq (Finset.sum_sdiff hJA)).symm

theorem packet_notP_of_negative_sum {S : Finset ℂ} {W : ℂ → ℂ} {v : ℂ}
    (hS : ∀ p ∈ S, 0 < p.re ∧ p.re < 1 ∧ riemannZeta p = 0)
    (hline : ∀ p : ℂ, p.re = 1 / 2 → 0 ≤ (W p).re)
    (he : v = ∑ p ∈ S, (packetMultiplicity p : ℂ) * W p) (hneg : v.re < 0) : ¬ P := by
  intro hP
  rw [he, Complex.re_sum] at hneg
  apply (not_lt_of_ge (Finset.sum_nonneg (s := S) (f := fun p =>
    ((packetMultiplicity p : ℂ) * W p).re) ?_)) hneg
  intro p hp
  obtain ⟨hl, ht, hz⟩ := hS p hp
  have hnt : ¬ ∃ n : ℕ, p = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re, Complex.add_re] at hl <;>
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : p ≠ 1 := by rintro rfl; norm_num at ht
  have hn := hline p (hP p hz hnt h1)
  simpa [Complex.mul_re] using mul_nonneg (Nat.cast_nonneg (α := ℝ) (packetMultiplicity p)) hn
```

For the resolvent test, take \(W(z)=\sum_{j,k}\bar v_j K(a_j,a_k;z)v_k\). Its poles lie outside the tested disk, and on the critical line \(W(p)=|v^*u(p)|^2\), giving exactly the sign required by `hline`. The route is therefore a valid local refutation test. **The missing hypothesis is `hneg` for an actual ζ packet**: the tested disk cannot supply it for any vector, even with exact arithmetic, and its nonnegative forms say nothing about untested disks.
