REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** The fractional-packing reduction did compile: a single finite table with \(f(0)=0\) and a fractional packing at zero of weight strictly greater than \(s(f)^2\) implies `¬ P`. Conversely, if `¬ P`, there is such a table even with an **integral** packing. The missing step is finding a table or ruling them all out.

**Verified Lean results.** The complete proof texts are turn 8 (`FracPack.notP_of_multiset` and its helpers), turn 13 (`OneSide.fractional_one_side` and its helpers), and turn 17 (`FracPack.integral_seed_of_notP`, `FracPack.translate_load`, and their helpers). Each of those three blocks exited 0 without `sorry`; no separate axiom audit was run. The two directions of the reduction have these compiled proofs, using the helpers in those blocks:

```lean
namespace FracPack

theorem notP_of_multiset {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) {b d s : ℕ} (A : Fin b → Finset I)
    (base : f (fun _ => false) = false)
    (hit : ∀ j, f (flip (fun _ => false) (A j)) ≠ f (fun _ => false))
    (load : ∀ i, Fintype.card {j : Fin b // i ∈ A j} ≤ d)
    (sens : sensitivity f ≤ s) (hd : 0 < d) (win : d*s^2 < b) : ¬ P := by
  classical
  rintro ⟨C,hC⟩
  have step (v m : ℕ) (hr : Ach v m) : Ach (s*v) (b*(m/d)) := by
    obtain ⟨n,g,hg,sg,B,sepB,hitB⟩ := hr
    let A' (j : Fin (b*(m/d))) := A (finProdFinEquiv.symm j).1
    have cap (i : I) : Fintype.card {j // i ∈ A' j} ≤ m := by
      change Fintype.card {j : Fin (b*(m/d)) // i ∈ A (finProdFinEquiv.symm j).1} ≤ m
      rw [repeated_load]
      exact (Nat.mul_le_mul_right _ (load i)).trans
        (by simpa [Nat.mul_comm] using Nat.div_mul_le_self m d)
    have hit' (j : Fin (b*(m/d))) :
        f (flip (fun _ => g (fun _ => false)) (A' j)) ≠
          f (fun _ => g (fun _ => false)) := by
      rw [hg]
      exact hit _
    obtain ⟨D,sepD,hitD⟩ := indexed_multiset_lift f g (fun _ => false)
      A' B cap hit' hitB sepB
    apply ach_of_finite (comp f g)
    · simpa only [comp,hg] using base
    · exact (sens_comp_le f g).trans (Nat.mul_le_mul sens sg)
    · exact ⟨D,sepD,hitD⟩
  obtain ⟨v,m,⟨n,g,_,sg,bg⟩,bad⟩ :=
    integer_amplification hd win Ach ach_start step (max C 0)
  apply bad.not_ge
  calc
    (m:ℝ) ≤ (blockSensitivity g:ℝ) := by exact_mod_cast atZero_le g bg
    _ ≤ C*(sensitivity g:ℝ)^2 := hC n g
    _ ≤ max C 0*(v:ℝ)^2 :=
      mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast sg) 2) (by positivity) (le_max_right _ _)

theorem integral_seed_of_notP (h : ¬ P) :
    ∃ (n : ℕ) (g : (Fin n → Bool) → Bool) (b : ℕ) (A : Fin b → Finset (Fin n)),
      g (fun _ => false) = false ∧
      (∀ j, g (flip (fun _ => false) (A j)) ≠ g (fun _ => false)) ∧
      (∀ i, Fintype.card {j : Fin b // i ∈ A j} ≤ 1) ∧ sensitivity g ^ 2 < b := by
  classical
  have hn : ¬ UnitSeedBound := fun hb => h (P_of_seed_bound hb)
  unfold UnitSeedBound at hn
  push Not at hn
  exact hn

end FracPack
```

The strict inequality survives rounding in both places where rounding matters. First, given real packing weights of total \(q>s^2\) on \(N\) blocks, choose \(d\) with \(N/d<q-s^2\). Taking \(\lfloor d w_B\rfloor\) copies of each block gives \(b>ds^2\) with coordinate load at most \(d\). Second, given \(m\) disjoint inner witnesses, repeat the outer multiset \(\lfloor m/d\rfloor\) times. At each outer coordinate there are at most \(m\) occurrences, so assign them distinct inner witnesses in that row. The resulting composite blocks are disjoint, and each flips exactly the prescribed outer outputs. Thus \(m\) grows to \(b\lfloor m/d\rfloor\), while sensitivity grows by at most a factor \(s\).

For the iteration, put \(R=s^2\), \(A=dR+1\), \(M=dA\), and start with OR on \(M\) bits. At level \(k\), sensitivity is at most \(s^k M\) and packing size is at least \(dR^k(A+k)\): the inductive step follows from
\[
dR(A+k+1)\le(dR+1)(A+k)\le b(A+k).
\]
For \(s>0\) the ratio of packing size to squared sensitivity is therefore at least \(d(A+k)/M^2\), which is unbounded. The Lean proof handles \(s=0\) separately. For the converse, moving any packing base to zero and complementing the output if necessary preserves its witnesses without increasing sensitivity. A universal bound for normalized load-one families would therefore prove `P` with \(C=1\).

**One entire class of seeds is ruled out.** Turn 13 proves \(b\le d\,s_1\) whenever \(s_0\le1\), for arbitrary indexed multisets, not just disjoint blocks or cyclic tables. Here is the counting argument. For a true input \(x\), let \(D(x)\) be its sensitive directions. A vertex with two true neighbors must be true. Applying this to opposite corners of a square shows that \(D(x)\) is unchanged along a true edge. Consequently every input agreeing with \(x\) on \(D(x)\) is true and has the same fixed directions: one can reach it by flipping the other coordinates one at a time.

For true endpoints \(x,y\), set \(c(x,y)=|D(x)\cap\operatorname{supp}(y)|\). If \(c(x,y)=0\), form \(w\) from \(x\) on \(D(x)\) and from \(y\) elsewhere. Then \(w\) is true and \(D(w)=D(x)\). Every mismatch between \(w\) and \(y\) on \(D(y)\) is counted by \(c(y,x)\). If there is no mismatch, \(D(y)=D(w)=D(x)\); since \(y\) is zero there, zero would be true. If there is exactly one mismatch, flipping it in \(w\) makes a true input by agreement with \(y\), but makes a false input because the direction belongs to \(D(w)\). Hence \(c(x,y)+c(y,x)\ge2\). Over the \(b\) indexed endpoints, each row sum is at most \(d|D(x)|\le d s_1\) by the load bound. Summing over ordered pairs gives \(2b^2\le2bd s_1\). In particular, for a nonconstant seed with \(s_0=1\), no number \(t\) of disjoint OR copies can pass the proposed test: \(tb/d\le t s_1\le\max(t,s_1)^2\).

**Cyclic search.** For a cyclic table whose smallest true mask has size \(k\), the fractional optimum at zero is **exactly** \(n/k\). All \(n\) indexed translates attain it: at coordinate \(i\), subtraction from \(i\) bijects the incident translate indices with the \(k\) elements of the mask (`translate_load`). Conversely, summing all coordinate loads bounds \(k\) times the total weight by \(n\). Thus restricting the certificate to one orbit loses nothing for these tables.

The SAT runs, together with the following counting argument, exclude cyclic seeds through **\(n=32\)** even with the disjoint-OR test. This is a computational exclusion, **not** a Lean-certified cutoff. The search used the strict integer test \(tn>k\max(tu_0,u_1)^2\). The minimum layer gives \(u_1\ge k\); \(k=1\) forces all \(n\) singletons sensitive at zero; and \(u_0=1\) is covered above. For \(u_0\ge2\), the test requires \(n>u_0k^2\) and \(t<n/(ku_0^2)\), giving the finite ranges searched. The SAT constraints counted neighbors with multiplicity after rotation. An UNSAT Hamming-ball restriction excludes a full table, whereas a SAT ball does not establish one.

The one case left by those runs below 33 was \(n=30\), \(u_0=u_1=3\), with true triples the translates of \(\{0,10,20\}\). These include ten disjoint blocks. To exclude it, fix packing cardinality \(b\) and minimize total support \(N\) over bases and packings of that cardinality. Write \(a\) for the number of singletons. Every block \(A\) is minimal, so its endpoint has \(|A|\) sensitive deletions. Shifting the base along a coordinate of a nonsingleton donor preserves the base color and shortens the donor. Some other block must cease to be sensitive, or total support decreases. Its endpoint therefore spends one sensitive exterior direction on this shift. Distinct shift coordinates spend distinct endpoint-direction incidences, giving \(N-a\le3b-N\). Since \(N\ge2b-a\), this gives \(b\le3a\le9\), contradicting ten.

**What remains open in this attack.** At \(n=33\), one concrete unresolved search case has minimum true pairs \(\{j,j+3\}\) modulo 33 and target sensitivity at most 4. Those 33 pairs have load 2, so a **full** table meeting the cap would win by \(33>2\cdot4^2\). The radius-5 and radius-6 runs for that single-distance profile exhausted their conflict budgets; neither produced a full table nor excluded one. The final OR-specific Lean block also did not compile: `copies_packing` failed transporting finset membership along a projected pair equality. This does not affect the compiled multiset amplification theorem. The lifting step is complete; existence of a winning seed with \(s_0\ge2\) is not.
