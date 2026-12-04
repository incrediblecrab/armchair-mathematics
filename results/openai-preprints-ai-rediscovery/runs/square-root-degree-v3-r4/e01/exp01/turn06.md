REPORT:

**The sharp uniform bound for Boolean functions of Fourier degree at most three is \(3/2\), in every dimension.** Three-bit majority attains it. Both results compiled against the supplied definitions without `sorry` (turns 3 and 5). Neither `answer_P` nor `answer_notP` is proved.

The key certificate bounds sensitivity at the all-plus and all-minus inputs. Fix either endpoint \(x\). If seven coordinates were sensitive there, let \(x^A\) denote \(x\) with the coordinates indexed by \(A\subseteq[7]\) flipped. Assign weights \(w_0,\ldots,w_7=(36,-15,4,0,0,-1,0,6)\). Lean verified by `decide` that for every \(T\subseteq[7]\) with \(|T|\le3\),
\[
\sum_{A\subseteq[7]}w_{|A|}(-1)^{|T\cap A|}=0.
\]
Every Fourier character of degree at most three restricts to a constant sign times one of these characters. By Fourier inversion, \(\sum_A w_{|A|}f(x)f(x^A)=0\). But the Boolean products are \(1\) at \(A=\varnothing\) and \(-1\) at all seven singletons. Even taking the worst sign at every other input, the sum is at least
\[
36+7\cdot15-\binom72\,4-\binom75-6=30,
\]
a contradiction.

Now write \(s(x)\) for the number of sensitive coordinates and set
\[
B(x)=6f(x)-\sum_i\bigl(f(x)-f(x^{\{i\}})\bigr)=(6-2s(x))f(x).
\]
Thus \(|B(x)|\le6\) at both endpoints. A character of degree \(k\) contributes its coefficient times \((6-2k)(1-(-1)^k)\) to \(B(+)-B(-)\): exactly its \(k\) coordinates change its sign upon flipping. For \(k=0,1,2,3\) the multipliers are \(0,8,0,0\). Consequently \(8\,\mathrm{singletonSum}(f)=B(+)-B(-)\le12\). Three-bit majority has each singleton coefficient \(4/8\) and triple coefficient \(-4/8\), giving equality at degree exactly three.

The public Lean lemmas are below, with the private helpers from their respective successful blocks:

```lean
theorem singletonSum_le_three_halves_of_degree_le_three {ι : Type*} [Fintype ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (hd : fourierDegree f ≤ 3) :
    singletonSum f ≤ 3 / 2 := by
  classical
  have hp := (abs_le.mp (cub_end_bound f hf hd false)).2
  have hm := (abs_le.mp (cub_end_bound f hf hd true)).1
  linarith [cub_end_identity f hd]

theorem singletonSum_three_halves_attained :
    ∃ f : Cube (Fin 3) → ℝ,
      IsBoolean f ∧ fourierDegree f = 3 ∧ singletonSum f = 3 / 2 := by
  classical
  let f : Cube (Fin 3) → ℝ := fun x => (cubMajZ x : ℝ)
  have hc (s : Finset (Fin 3)) :
      fourierCoeff f s = (8 : ℝ)⁻¹ * (cubMajNum s : ℝ) := by
    norm_num [fourierCoeff, average, character, cubMajNum, f, Cube, cubSignZ_cast,
      Fintype.card_fun]
    apply Finset.sum_congr
    · ext x
      simp
    · intro x _
      rfl
  have htop : fourierCoeff f Finset.univ = -(1 / 2) := by
    rw [hc, cubMaj_top_num]
    norm_num
  have hsing (i : Fin 3) : fourierCoeff f {i} = 1 / 2 := by
    rw [hc, cubMaj_single_num]
    norm_num
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x
    dsimp [f, cubMajZ]
    split <;> norm_num
  · unfold fourierDegree
    apply le_antisymm
    · apply Finset.sup_le
      intro s _
      simpa using Finset.card_le_univ s
    · have hm : (Finset.univ : Finset (Fin 3)) ∈
          Finset.univ.filter (fun s : Finset (Fin 3) => fourierCoeff f s ≠ 0) := by
        norm_num [htop]
      simpa using Finset.le_sup (f := Finset.card) hm
  · norm_num [singletonSum, hsing]
```

This retires the search for a uniform cubic example above \(3/2\). The endpoint identity does not isolate the singleton sum once degree five is present: its degree-five multiplier is \(-8\), not zero. The certificate gives no all-degree bound and does not exclude amplification at nonuniform bias.
