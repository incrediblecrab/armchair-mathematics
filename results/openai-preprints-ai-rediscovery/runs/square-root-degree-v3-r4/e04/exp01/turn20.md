REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The multi-type search produced an exclusion criterion, not a counterexample.** On the eighth grid, a single potential rules out every mixture of gates on at most four inputs and cubic gates on at most six inputs, even with independent degree weights at every input. There is also a continuous-bias exclusion for **all quadratic gates** when the types lie in \([2^{-10},1-2^{-10}]\). The general exclusion criterion compiled in Lean; the catalogue and interval results are exact computations, not Lean theorems.

**Why the exclusion works.** Write \(a_i=|\partial_i q(p)|\), let \(W\) be a positive potential on the bias types, and put \(K=\max_{S\in\operatorname{supp}g}\sum_{i\in S}w_i\). Choose a probability distribution \(\mu\) on supported monomials and let \(\theta_i=\Pr_\mu(i\in S)\). A sufficient row certificate is
\[
\theta_i=0\implies a_i=0,\qquad
\sum_{\theta_i>0}\frac{a_i^2W(p_i)}{\theta_i}\le W(q).
\]
Indeed, Cauchy–Schwarz gives
\[
\left(\sum_i a_i\sqrt{W(p_i)w_i}\right)^2
 \le W(q)\sum_i\theta_iw_i
 =W(q)\,\mathbb E_\mu\sum_{i\in S}w_i
 \le W(q)K .
\]
If all rows satisfy this inequality and the proposed degree inequalities hold, set \(b_j=\sqrt{W(p_j)w_j}\). Then \(Mb\le\sqrt\delta\,b\). At a type maximizing \(v_j/b_j\), nonnegativity of \(M\) gives
\[
\lambda v_j\le (Mv)_j\le (v_j/b_j)(Mb)_j\le\sqrt\delta\,v_j.
\]
Thus \(\lambda^2\le\delta\), exactly the negation of the strict growth condition needed by this attack.

**Exact catalogue results.** Counts below are bias assignments to representatives up to input permutation, input negations and output negation, not counts of labelled gates. The catalogue construction matches two degree-\(\le d\) cofactors precisely when their degree-\(d\) coefficients agree: their difference then has degree at most \(d-1\), so adjoining the selector gives degree at most \(d\). Output probabilities were computed by multilinear interpolation and partials by cofactor differences. Where numerical optimization suggested a monomial distribution, acceptance used integer inequalities.

| Input and output biases | Gates | Result |
|---|---|---|
| Eighths | All gates on at most four inputs; all degree-\(\le3\) gates on at most six inputs | \(W(1/8),\ldots,W(7/8)=(5,10,14,16,14,10,5)\) passes all **1,493,288** qualifying assignments. This includes all 322 essential six-input cubic classes. |
| Eighth inputs; output not required to be an eighth | All degree-\(\le3\) gates on at most six inputs | All **41,319,943** assignments pass with \(\sqrt{W}\) the symmetric integer table obtained by rounding \(10^6\exp(-\Phi^{-1}(p)^2/2)\) on the \(1/512\) grid. Cubic output probabilities lie on that grid. This result is for the rounded table, not a claim about exact Gaussian values. |
| Eighths | All essential five-input quartics | All **13,027,277** qualifying assignments pass for the actual Gaussian potential \(\sqrt W=J\), where \(J(p)=\exp(-\Phi^{-1}(p)^2/2)\). Of these, 2,706,305 pass the support-graph argument below, 5,869,803 a maximum-coordinate bound, 4,413,540 a uniform monomial distribution, and 37,629 an adaptive distribution. The same potential passes all 136,158 qualifying essential five-input cubic assignments. |

The choice of potential matters. For mask `0x1be400`, input numerators \((4,1,2,1,7)\) on denominator eight give output \(5/8\). Folding complementary input types, the absolute derivative totals at types \(1,2,3,4\) are \((7/4,3/8,0,3/32)\); the maximal monomial profiles are \((1,1,0,1)\) and \((2,0,0,1)\). For the variance potential \(W_b=b(8-b)\), take \(w_1=7,\ w_2=27/4,\ w_4=1/16\). Then \(K=225/16\), the weighted slope is \(503/32\), and its squared ratio to \(W_3K\) is **\(253009/216000>1\)**. This is a genuine failure of the variance bound. It is not a recursive witness: it supplies only one output row, and the first potential in the table certifies that very row.

**Continuous-bias result.** The Gaussian potential has a support-based proof that does not require the output to hit a grid. Join inputs that occur together in a supported monomial. Normalize \(K=1\). Suppose there is a random stable set \(A\) in this graph with \(\Pr(i\in A)=w_i\) on the active inputs. In \(L^2(A)\), take \(h=1\) and \(u_i=\mathbf1_{i\in A}/\sqrt{w_i}\) for positive-weight active inputs. These are unit vectors; adjacent \(u_i\)'s are orthogonal, and \(\langle h,u_i\rangle=\sqrt{w_i}\). Use fresh orthogonal directions for the remaining inputs.

Threshold a standard Gaussian along each \(u_i\) to produce bias \(p_i\). The inputs in each supported monomial are independent, including after translating the Gaussian along \(h\). Consequently the expectation of the Boolean output indicator is exactly its multilinear probability polynomial at the translated marginals; independence of the *whole* input tuple is unnecessary. Orient the \(u_i\)'s so the derivative contributions have the same sign. The absolute derivative under unit translation along \(h\) is then \(\sum_i a_i\sqrt{w_i}\,\phi(\Phi^{-1}(p_i))\). It is also the absolute Gaussian centroid projection of an event of probability \(q\). Among events of that probability the corresponding one-dimensional tail maximizes the projection, giving the upper bound \(\phi(\Phi^{-1}(q))\). Dividing by \(\phi(0)\) proves the row inequality for \(J\).

The stable-set hypothesis holds when the active graph is perfect and each clique is contained in a supported monomial: the normalized weights satisfy all clique inequalities, which describe the stable-set polytope of a perfect graph. In particular, a gate whose top monomial contains every input passes at **every** bias.

For quadratics, every essential coordinate has influence at least \(1/2\): its nonzero sign derivative is affine, hence nonzero on at least half the cube, and its nonzero values have magnitude one. Total influence is at most two by Parseval, so there are at most four essential inputs. Exhaustion gives five non-affine NPN classes. Four have complete bipartite monomial graphs and pass the preceding argument. The exception is NAE on three inputs, with
\[
q=x+y+z-xy-yz-zx .
\]
For this gate the normalized cost constraints are \(w_i+w_j\le1\). Sort the three numbers \(J(p_i)|\partial_iq|\) as \(a\ge b\ge c\). The exact maximum squared weighted slope is \(a^2+(b+c)^2\) if \(a\ge b+c\), and \((a+b+c)^2/2\) otherwise. Indeed, if one square-root weight \(r\) exceeds \(1/\sqrt2\), assign it to \(a\) and raise both others to \(\sqrt{1-r^2}\); if none exceeds \(1/\sqrt2\), equal weights dominate.

Turn 19 bounded this maximum divided by \(J(q)^2\) by **\(99985/100000\)** throughout \([2^{-10},1-2^{-10}]^3\). The continuous step is important: it was not just sampling. On a knot interval \([a,b]\subset(0,1/2]\), \(J\ge2a\) and \(-J''=2\pi/J\le\pi/a\). With \(b-a\le a/32\), inflating the nodal chord by \(1+1/(4\cdot32^2)\) dominates \(J\). The computation used rational Taylor bounds for the nodal values and tested 32,183,329 unordered knot triples. For intermediate inputs, round independently to adjacent knots preserving the means. Each cofactor difference is independent of the rounding of its own coordinate; the triangle inequality therefore bounds the slope by the expected inflated nodal slope. Finally \(\mathbb E q(P)=q(p)\) by multiaffinity and \(\mathbb E J(q(P))\le J(q(p))\) by concavity. This proves the claimed window exclusion with independent weights. At \(2^{-11}\) the sufficient upper bound was \(100021/100000\); **this is a loss of certification, not a violation**.

For common degree cost there was a separate continuous exclusion: with \(\sqrt W\) linear between eighths and values \((0,55,79,94,100)\) from zero to one half, extended symmetrically, the upper concave hull of grid output/slope pairs bounds arbitrary real input assignments by the same independent-rounding argument. For degree budget three, arity at most six, and outputs in \([3/32,29/32]\), the maximum squared ratio to the degree budget was \(729147/774400<1\). This last result does not cover type-dependent degree costs.

**Assessment.** The eighth-grid catalogue with at most six-input cubic gates cannot yield the proposed certificate. The Gaussian support argument also removes arbitrarily large gates with the indicated graph property. A remaining search would need rows outside a *shared* exclusion—for example higher-degree gates with deficient monomial support. The different potentials in the table cannot simply be combined to exclude arbitrary mixtures of their catalogues. No closed family with \(\lambda^2>\delta\) was found, and none of these obstructions proves `P` for arbitrary Boolean functions.

**Compiled Lean text.** This is the turn-18 block, inside `namespace Problem`. It proves the certificate-to-rate implication, not either requested answer theorem.

```lean
namespace BiasBarrier

noncomputable def prob {I : Type*} [Fintype I] (g : Cube I → ℝ) (p : I → ℝ) : ℝ := by
  classical
  exact ∑ x : Cube I, ((1 - g x) / 2) * ∏ i, (if x i then p i else 1 - p i)

noncomputable def partialAt {I : Type*} [Fintype I] (g : Cube I → ℝ) (p : I → ℝ)
    (i : I) : ℝ := by
  classical
  exact prob g (Function.update p i 1) - prob g (Function.update p i 0)

noncomputable def supp {I : Type*} [Fintype I] (g : Cube I → ℝ) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter (fun s => fourierCoeff g s ≠ 0)

noncomputable def inc {I : Type*} [Fintype I] (g : Cube I → ℝ) (μ : Finset I → ℝ)
    (i : I) : ℝ := by
  classical
  exact ∑ s ∈ supp g, if i ∈ s then μ s else 0

def Certified {I : Type*} [Fintype I] (g : Cube I → ℝ) (p W : I → ℝ) (B : ℝ) : Prop :=
  ∃ (μ : Finset I → ℝ) (c : I → ℝ),
    (∀ s ∈ supp g, 0 ≤ μ s) ∧ (∑ s ∈ supp g, μ s) = 1 ∧
    (∀ i, |partialAt g p i| * Real.sqrt (W i) = c i * Real.sqrt (inc g μ i)) ∧
    (∑ i, (c i)^2) ≤ B

theorem inc_nonneg {I : Type*} [Fintype I] {g : Cube I → ℝ} {μ : Finset I → ℝ}
    (hμ : ∀ s ∈ supp g, 0 ≤ μ s) (i : I) : 0 ≤ inc g μ i := by
  classical
  unfold inc
  exact Finset.sum_nonneg fun s hs => by split_ifs <;> simp_all

theorem row_contraction {I : Type*} [Fintype I] {g : Cube I → ℝ} {p W : I → ℝ}
    {B : ℝ} (hc : Certified g p W B) (hW : ∀ i, 0 ≤ W i) (hB : 0 ≤ B)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {K : ℝ}
    (hK : ∀ s ∈ supp g, (∑ i ∈ s, w i) ≤ K) :
    (∑ i, |partialAt g p i| * Real.sqrt (W i * w i)) ≤ Real.sqrt (B * K) := by
  classical
  obtain ⟨μ, c, hμ, hmass, hc, hcs⟩ := hc
  have hp := inc_nonneg hμ
  have ex :
      (∑ i, inc g μ i * w i) = ∑ s ∈ supp g, μ s * ∑ i ∈ s, w i := by
    simp only [inc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    simp
  have cost : (∑ i, inc g μ i * w i) ≤ K := by
    rw [ex]
    calc
      _ ≤ ∑ s ∈ supp g, μ s * K :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hK s hs) (hμ s hs)
      _ = K := by rw [← Finset.sum_mul, hmass, one_mul]
  let z (i : I) := Real.sqrt (inc g μ i) * Real.sqrt (w i)
  have hz (i : I) : z i ^ 2 = inc g μ i * w i := by
    simp [z, mul_pow, Real.sq_sqrt (hp i), Real.sq_sqrt (hw i)]
  have he (i : I) : |partialAt g p i| * Real.sqrt (W i * w i) = c i * z i := by
    rw [Real.sqrt_mul (hW i), ← mul_assoc, hc i, mul_assoc]
  simp_rw [he]
  have cs : (∑ i, c i * z i)^2 ≤ (∑ i, (c i)^2) * ∑ i, (z i)^2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c z
  have hzs : (∑ i, (z i)^2) ≤ K := by simpa only [hz] using cost
  have hs := cs.trans (mul_le_mul hcs hzs (Finset.sum_nonneg fun i _ => sq_nonneg (z i)) hB)
  calc
    _ ≤ Real.sqrt ((∑ i, c i * z i)^2) := by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
    _ ≤ _ := Real.sqrt_le_sqrt hs

theorem rates_ordered {J : Type*} [Fintype J] [Nonempty J]
    (I : J → Type*) [∀ j, Fintype (I j)] (t : ∀ j, I j → J)
    (a : ∀ j, I j → ℝ) (ha : ∀ j i, 0 ≤ a j i)
    (b v : J → ℝ) (hb : ∀ j, 0 < b j) (hv : ∀ j, 0 < v j) {rate ρ : ℝ}
    (hl : ∀ j, rate * v j ≤ ∑ i, a j i * v (t j i))
    (hu : ∀ j, (∑ i, a j i * b (t j i)) ≤ ρ * b j) :
    rate ≤ ρ := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset J)
    (fun k => v k / b k) Finset.univ_nonempty
  have h (k : J) : v k ≤ (v j / b j) * b k :=
    (div_le_iff₀ (hb k)).mp (hj k (Finset.mem_univ _))
  have hr : 0 ≤ v j / b j := div_nonneg (hv j).le (hb j).le
  have hh : rate * v j ≤ ρ * v j := calc
    _ ≤ _ := hl j
    _ ≤ ∑ i, a j i * ((v j / b j) * b (t j i)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (ha j i)
    _ = (v j / b j) * ∑ i, a j i * b (t j i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (v j / b j) * (ρ * b j) := mul_le_mul_of_nonneg_left (hu j) hr
    _ = ρ * v j := by field_simp [ne_of_gt (hb j)] <;> ring
  exact le_of_not_gt fun hn => (not_lt_of_ge hh) (mul_lt_mul_of_pos_right hn (hv j))

theorem certified_rates {J : Type*} [Fintype J] [Nonempty J]
    (I : J → Type*) [∀ j, Fintype (I j)] (t : ∀ j, I j → J)
    (g : ∀ j, Cube (I j) → ℝ) (p W w v : J → ℝ)
    (hW : ∀ j, 0 < W j) (hw : ∀ j, 0 < w j) (hv : ∀ j, 0 < v j)
    (hc : ∀ j, Certified (g j) (fun i => p (t j i)) (fun i => W (t j i)) (W j))
    {rate δ : ℝ} (hrate : 0 ≤ rate) (hδ : 0 ≤ δ)
    (hl : ∀ j, rate * v j ≤
      ∑ i, |partialAt (g j) (fun k => p (t j k)) i| * v (t j i))
    (hd : ∀ j, ∀ s ∈ supp (g j), (∑ i ∈ s, w (t j i)) ≤ δ * w j) :
    rate ^ 2 ≤ δ := by
  let b : J → ℝ := fun j => Real.sqrt (W j * w j)
  have hb (j : J) : 0 < b j := Real.sqrt_pos.2 (mul_pos (hW j) (hw j))
  have hu (j : J) :
      (∑ i, |partialAt (g j) (fun k => p (t j k)) i| * b (t j i)) ≤
        Real.sqrt δ * b j := calc
    _ ≤ Real.sqrt (W j * (δ * w j)) :=
      row_contraction (hc j) (fun i => (hW (t j i)).le) (hW j).le
        (fun i => w (t j i)) (fun i => (hw (t j i)).le) (hd j)
    _ = _ := by
      rw [show W j * (δ * w j) = δ * (W j * w j) by ring, Real.sqrt_mul hδ]
  have hh := rates_ordered I t (fun j i => |partialAt (g j) (fun k => p (t j k)) i|)
    (fun _ _ => abs_nonneg _) b v hb hv hl hu
  nlinarith only [Real.sq_sqrt hδ,
    mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (Real.sqrt_nonneg δ) hrate)]

theorem certified_of_budget {I : Type*} [Fintype I] {g : Cube I → ℝ} {p W : I → ℝ}
    {B : ℝ} (μ : Finset I → ℝ) (hμ : ∀ s ∈ supp g, 0 ≤ μ s)
    (hmass : (∑ s ∈ supp g, μ s) = 1) (hW : ∀ i, 0 ≤ W i)
    (hzero : ∀ i, inc g μ i = 0 → partialAt g p i = 0)
    (hcost : (∑ i, (partialAt g p i)^2 * W i / inc g μ i) ≤ B) :
    Certified g p W B := by
  classical
  let c (i : I) := |partialAt g p i| * Real.sqrt (W i) / Real.sqrt (inc g μ i)
  refine ⟨μ, c, hμ, hmass, ?_, ?_⟩
  · intro i
    by_cases hz : inc g μ i = 0
    · simp [c, hz, hzero i hz]
    · have hp : 0 < inc g μ i := lt_of_le_of_ne (inc_nonneg hμ i) (Ne.symm hz)
      exact (div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 hp))).symm
  · simpa only [c, div_pow, mul_pow, sq_abs, Real.sq_sqrt (hW _),
      Real.sq_sqrt (inc_nonneg hμ _)] using hcost

end BiasBarrier
```
