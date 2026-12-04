REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The affine-cover inequality compiled in Lean, and the six-bit cubic has exact minimum cover cost \(3\). But fixing any one input raises the minimum to \(13/4\), while the degree remains \(3\).** Thus a cover-cost bound of \(d\) is false. A bound of \(Ad\) remains possible, but requires \(A\ge 13/12\).

**Exact certificate for the six-bit cubic.** Let \(G\) be the group of signed coordinate permutations preserving the two-color partition of `0x7ff8eca8eac8e001`, allowing the colors to be exchanged. It has order \(120\). Give weight \(1/5\) to each distinct cell in these two \(G\)-orbits and zero to all other cells:

| Representative cell, as a set of point indices | Orbit size | Cell cost |
|---|---:|---:|
| \(\{0,13,19,30,39,42,52,57\}\) | 10 | 0 |
| \(\{1,2,17,18,33,34,49,50\}\) | 30 | 4 |

Every point lies in exactly five of these monochromatic cells. The cover cost is therefore \(30(1/5)(8/64)4=3\).

For the matching lower bound, take the dual function \(h(x)\) with values \((-18,4,6,0)\) at \(\min(|x|,6-|x|)=(0,1,2,3)\), respectively, where \(|x|\) is Hamming weight. Turn 1 checked the integer inequality \(\sum_{x\in A}h(x)\le |A|c(V_A)\) on **all 2,296 monochromatic affine cells**. The enumeration is exhaustive: on adjoining bit \(i\), a new direction space is uniquely determined by its intersection \(U\) with the old coordinates and a coset \(t+U\) giving its upper half \(2^i+t+U\). This yields 2,825 direction spaces; enumerating their cosets and testing monochromaticity gives the cells. For any fractional cover, multiplying the checked inequalities by \(w_A/64\) and summing gives a lower bound of
\[
\mathbb E h=\frac{2(-18)+12(4)+30(6)+20(0)}{64}=3.
\]

**Restrictions.** Turn 2 recovered rational primal and dual certificates and checked feasibility and equality of their objectives exactly. The LP solver was used to find the certificates, not to certify the values. Here are all restriction classes up to signed coordinate permutations and output complementation; entries in each column correspond in order.

| Free bits | Representative truth tables (hex) | Multiplicities | Degrees | Minimum costs |
|---:|---|---|---|---|
| 5 | `7eeefac0` | 12 | 3 | \(13/4\) |
| 4 | `7eee`, `eac8` | 30, 30 | 3, 3 | \(5/2,5/2\) |
| 3 | `1`, `7e`, `88`, `a8` | 20, 20, 60, 60 | 3, 2, 2, 3 | \(3/2,2,3/2,7/4\) |
| 2 | `0`, `1`, `a` | 60, 120, 60 | 0, 2, 1 | \(0,3/2,1\) |
| 1 | `0`, `1` | 120, 72 | 0, 1 | \(0,1\) |
| 0 | `0` | 64 | 0 | \(0\) |

In particular, the \(13/4\) obstruction has a short certificate. For `7eeefac0`, the primal cell-orbit representatives, encoded as membership bitmasks, are `f`, `a`, `80000008`, `30c030c0`, with respective per-cell weights \(1/5,3/10,1/5,1/2\). The dual point-orbit representatives \(0,1,3,6,7,13,31\) have values \(1,3,5,2,5,5,3\); omitted orbits have value zero. Both certificates use the symmetry group of this five-bit table. These finite optima were checked in Python with rational arithmetic, not formalized in Lean.

**Lean result.** Turn 5 compiled `Problem.AffineBudget.local_bound` and `Problem.AffineBudget.affine_cover_bound` without `sorry`. The key is that on an affine cell, \(Z=\sum_i\operatorname{sign}(x_i)\) has character coefficient \(B_u\) equal to the sum of the coordinate signs in fiber \(u\). Subtracting a constant \(r\) changes only the empty-character coefficient. Orthogonality therefore gives
\[
\mathbb E_A[(Z-r)^2]=(B_\varnothing-r)^2+\sum_{u\ne\varnothing}B_u^2\ \ge\ n-c(V_A),
\]
since each odd-sized nonempty-character fiber has odd integer \(B_u\), hence \(B_u^2\ge1\). Take \(r=L f|_A\), where \(L=\operatorname{singletonSum} f\). Mixing the cells gives \(\mathbb E[(Z-Lf)^2]=n-L^2\), using \(\mathbb E[Z^2]=n\), \(\mathbb E[fZ]=L\), and \(f^2=1\). This proves \(L^2\le\mathbb E[c(V_A)]\).

The compiled main lemma, using the definitions and helpers from turn 5, is:

```lean
theorem affine_cover_bound {ι J : Type*} [Fintype ι] [Fintype J]
    {κ : J → Type*} [∀ j, Fintype (κ j)]
    (point : ∀ j, Cube (κ j) → Cube ι) (s : ∀ j, ι → Finset (κ j)) (b : J → ι → Bool)
    (ha : ∀ j y i, sign (point j y i) = sign (b j i) * character (s j i) y)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1)
    (hmix : ∀ g : Cube ι → ℝ, average g = ∑ j, p j * average (fun y => g (point j y)))
    (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hmono : ∀ j, ∃ v : ℝ, ∀ y, f (point j y) = v) :
    (singletonSum f)^2 ≤ ∑ j, p j * cost (s j) := by
  let L := singletonSum f
  have hc : average (fun x => f x * score x) = L := by
    simp [L, score, Finset.mul_sum, avg_sum, singletonSum, fourierCoeff, character]
  have ex (x : Cube ι) : (score x - L * f x)^2 =
      (score x)^2 + (-(2*L)) * (f x * score x) + L^2 := by
    rcases hf x with h | h <;> rw [h] <;> ring
  have he : average (fun x => (score x - L * f x)^2) = (Fintype.card ι : ℝ) - L^2 := by
    simp only [ex, avg_add, avg_scale, avg_const, hc, score_energy]
    ring
  have hh : ∑ j, p j * ((Fintype.card ι : ℝ) - cost (s j)) ≤
      ∑ j, p j * average (fun y => (score (point j y) - L * f (point j y))^2) := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j)
    obtain ⟨v, hv⟩ := hmono j
    simpa only [hv] using local_bound (point j) (s j) (b j) (ha j) (L*v)
  rw [← hmix (fun x => (score x - L * f x)^2), he] at hh
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul] at hh
  change L^2 ≤ _
  linarith
```

The remaining gap is the existence of a cheap cover, not the inequality for a given cover. The five-bit restriction rules out both coefficient \(1\) and monotonicity of the optimum under restriction; it does not rule out a universal constant.
