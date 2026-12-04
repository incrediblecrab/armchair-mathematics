REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained a quantitative obstruction for the proposed quartic: **every rectangular norm embedding must have, at one of four explicit sign points, a squared singular value at most \(7\), while its largest squared singular value there is \(8\) with multiplicity at least three.** Consequently both matrix dimensions must be at least \(4\). For a symmetric pencil representing the cone, the stronger size bound is **\(N\ge 7\)**. The axis and sign-gap lemmas and the abstract tangent-sphere lemma compiled in Lean; the multiplicity and size bounds below are mathematical corollaries, not separately compiled theorems.

**The forced gap.** Write \(L(x)=x_1A+x_2B+x_3C+x_4V\) and suppose \(\|L(x)\|_{\mathrm{op}}^2=a(x)+\sqrt{h(x)}\). First, \(V^\top V\) must have eigenvalue **exactly \(1\)**, although its largest eigenvalue is \(3\). To see this, put \(U=A+B+C\) and form the polynomial
\[
D(s,w,r)=\det\!\left((6s^2+2w^2+r)I-(sU+wV)^\top(sU+wV)\right).
\]
On \(x=(s,s,s,w)\), the norm identity gives \(D=0\) whenever \(r\ge0\) and \(r^2=3s^4+w^4-4s^3w\). Substitute
\[
(s,w,r)=\bigl(2k,\ 1-2k-2k^2,\ (4k+2k^2-1)(1+2k^2)\bigr).
\]
The squared relation holds identically, and \(r>0\) for \(k>1\). Thus the substituted polynomial vanishes identically. At \(k=0\) this gives \(D(0,1,-1)=\det(I-V^\top V)=0\).

Choose a unit \(v\) in that kernel. Then \(\|Vv\|^2=1\), while testing the first three coordinate axes gives \(\|Av\|^2,\|Bv\|^2,\|Cv\|^2\le2\). For \(\sigma=(s,t,st,1)\), averaging over \(s,t\in\{-1,1\}\) cancels every cross term:
\[
\frac14\sum_{\sigma}\|L(\sigma)v\|^2
=\|Av\|^2+\|Bv\|^2+\|Cv\|^2+\|Vv\|^2\le7.
\]
At every one of these sign points \(h(\sigma)=0\) and \(a(\sigma)=8\). Thus the gap below \(a-\sqrt h\) is at least \(1\) at a specified finite set of candidate points, not just strictly positive somewhere. Applying the same argument to the transpose permits taking the smaller Gram matrix; the result does not rely on padding a rectangular matrix with zero singular values.

**Multiplicity at the sign points.** Put \(H=L^\top L-aI\). At \(\sigma=(1,1,1,1)\), \(H(\sigma)\preceq0\); let \(E=\ker H(\sigma)\). In directions \(\hat d=(d_1,d_2,d_3,0)\), direct expansion gives
\[
h(\sigma+s\hat d)=2s^2\|d\|^2+O(s^3).
\]
For a unit vector \(z\), set \(F_i(z)=z^\top(\partial_i H)(\sigma)z\) for \(1\le i\le3\). Then
\[
\max_{z\in E,\ \|z\|=1} d\cdot F(z)=\sqrt2\,\|d\|.
\]
Indeed, testing any unit \(z\in E\) in the Rayleigh inequality at \(s>0\), dividing by \(s\), and letting \(s\downarrow0\) gives the upper bound. For attainment, take unit top eigenvectors \(z_s\) at the perturbed points. A convergent subsequence limits to a unit \(z\in E\), since the top eigenvalue tends to zero. In the expansion at \(z_s\), the constant term \(z_s^\top H(\sigma)z_s\) is nonpositive and the quadratic remainder is uniformly \(O(s^2)\). Dividing by \(s\) therefore gives \(d\cdot F(z)\ge\sqrt2\|d\|\).

Taking \(d=F(z)\) shows \(\|F(z)\|\le\sqrt2\) on the contact space. Taking any \(d\) of length \(\sqrt2\) and using attainment shows \(F(z)=d\) for some contact vector. Thus the image contains the entire radius-\(\sqrt2\) sphere. If \(\dim E\le2\), the three quadratic forms on its unit vectors have image in an affine plane: in two orthonormal coordinates they are linear combinations of \(u^2,uv,v^2\) with \(u^2+v^2=1\). This contradicts sphere attainment. The sign changes \(\operatorname{diag}(s,t,st,1)\) preserve \(a,h\), so the multiplicity bound holds at **all four** sign points. At the point furnished by the gap lemma, the three top singular directions and the lower singular direction are distinct.

**Why a representing symmetric pencil needs size at least seven.** Normalize it to \(tI-M(x)\). This loses no relevant dimensions: the time direction is interior, so if \(v\) is in the kernel of its PSD coefficient, testing both signs of a sufficiently small perturbation gives zero quadratic form on \(v\) for both perturbed PSD matrices. Both therefore annihilate \(v\), making it a common kernel vector. Delete the common kernel and normalize the remaining positive definite coefficient by congruence.

Now \(\lambda_{\max}M(x)=\sqrt{a+\sqrt h}\), and by replacing \(x\) by \(-x\), its negative is \(\lambda_{\min}M(x)\). Apply the contact argument to \(H=M^2-aI\). The perturbed maximizing vectors \(z_s\) can be chosen entirely from the **positive** extreme eigenspaces of \(M\), or entirely from its **negative** extreme eigenspaces. Their limits lie respectively in \(\ker(M(\sigma)-\sqrt8 I)\) and \(\ker(M(\sigma)+\sqrt8 I)\). The sphere-attainment argument thus applies to each space separately: each has dimension at least three. At the sign point with the forced gap, \(M(\sigma)\) also has an eigenvalue of absolute value at most \(\sqrt7\). This gives \(3+3+1=7\).

**Lean record.** The full successful Lean texts are in turns 1, 4, and 5. Turn 4 supersedes the failed elaborations in turns 2 and 3. Its key results are `Problem.QuarticCurve.curve_transfer`, `forced_axis_eigenvalue`, and the following compiled matrix obstruction, using the helpers from that block:

```lean
theorem forced_sign_gap {m n : ℕ} (A B C V : Matrix (Fin m) (Fin n) ℝ)
    (htop : ∀ x : Fin 3 → ℝ, 0 ≤ x 2 → (x 2)^2 = axialH (x 0) (x 1) →
      (axialMatrix (A+B+C) V x).det = 0)
    (hA : ∀ v, energy (A.mulVec v) ≤ 2*energy v)
    (hB : ∀ v, energy (B.mulVec v) ≤ 2*energy v)
    (hC : ∀ v, energy (C.mulVec v) ≤ 2*energy v) :
    ∃ (v : Fin n → ℝ) (s t : ℝ), v ≠ 0 ∧ s^2 = 1 ∧ t^2 = 1 ∧
      energy (signed (A.mulVec v) (B.mulVec v) (C.mulVec v) (V.mulVec v) s t) ≤
        7 * energy v := by
  have hz := forced_axis_eigenvalue (A+B+C) V htop
  obtain ⟨v, hv, hk⟩ : ∃ v : Fin n → ℝ, v ≠ 0 ∧
      ((1 : Matrix (Fin n) (Fin n) ℝ) - V.transpose * V).mulVec v = 0 := by
    first | exact Matrix.exists_mulVec_eq_zero_iff.mpr hz | exact?
  let g := fun s t => energy (signed (A.mulVec v) (B.mulVec v) (C.mulVec v) (V.mulVec v) s t)
  have he : g 1 1 + g 1 (-1) + g (-1) 1 + g (-1) (-1) ≤ 28 * energy v := by
    dsimp only [g]
    rw [sign_sum, energy_of_kernel V v hk]
    linarith only [hA v, hB v, hC v]
  have h : g 1 1 ≤ 7 * energy v ∨ g 1 (-1) ≤ 7 * energy v ∨
      g (-1) 1 ≤ 7 * energy v ∨ g (-1) (-1) ≤ 7 * energy v := by
    by_contra! h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    linarith
  rcases h with h | h | h | h
  · exact ⟨v, 1, 1, hv, by norm_num, by norm_num, h⟩
  · exact ⟨v, 1, -1, hv, by norm_num, by norm_num, h⟩
  · exact ⟨v, -1, 1, hv, by norm_num, by norm_num, h⟩
  · exact ⟨v, -1, -1, hv, by norm_num, by norm_num, h⟩
```

Turn 1 checked the tangent expansion and the obstruction to a real symmetric two-by-two tangent pencil. Turn 5 checked `Problem.QuarticContact.contact_section`, `sqrt_sign_ray`, `sign_contact_sphere`, and `contact_not_in_plane`.

**What remains unresolved:** an inner branch below \(8\) at a sign point is *required*, not forbidden. It does not change the operator norm. The contact calculation rules out small pencils but does not prevent a larger pencil from having both the required contact spaces and the required inner branch. This line yields size and multiplicity tests, not a size-independent contradiction or a counterexample to `P`.
