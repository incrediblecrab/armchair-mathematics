REPORT:

Neither `answer_P` nor `answer_notP` is proved. The translation gadget does give the proposed one-orbit reduction. Turn 5 checked the general routing identity, the uniform-address identity, the degree bound, and the signed transitivity lemmas. It did **not** compile end-to-end: the sole error was a 200,000-heartbeat `whnf` timeout at line 676, `addr_average i g`, inside `addr_average_any`. Thus I do not count the downstream `gadget_data`, `gadget_sum`, or `round_to_cube` as verified.

**Exact gadget calculation.** Let \(V=\mathbb F_2^m\), \(N=2^m\), and \(G(x,u,t)=g((x_{i+u+t\mathbf1})_{i\in V})\). For a data set \(S\subseteq V\), ordinary address set \(B\subseteq[m]\), and extra-address indicator \(e\in\{0,1\}\), the full coefficient is
\[
\widehat G(S,B,e)=
\mathbf1_{e\equiv |B|\pmod 2}\,
\frac1N\sum_{w\in V}(-1)^{B\cdot w}\widehat g(S+w).
\]
Indeed, conditioning on \(u,t\) and relabeling the uniform data gives \(\widehat g(S+u+t\mathbf1)\). Changing variables to \(w=u+t\mathbf1\) leaves \(w,t\) independent and uniform. The address character becomes \((-1)^{B\cdot w}(-1)^{t(|B|+e)}\); averaging over \(t\) gives the indicator.

Taking \(S=\{i\},B=\varnothing,e=0\) gives every data singleton exactly \(L(g)/N\). For \(S=\varnothing\), the summand \(\widehat g(\varnothing)\) is constant in \(w\), so every nonempty address-only coefficient vanishes, **without** assuming balance. Thus \(L(G)=L(g)\). The formula also sharpens the degree bound on paper to
\[
\deg G\le \deg g+m+(m\bmod 2):
\]
a surviving coefficient has \(|S|\le\deg g\) and even address degree \(|B|+e\le m+1\).

Complementing all inputs leaves \(u+t\mathbf1\) unchanged, so antipodality is preserved. For each \(b\in V\), the simultaneous changes \(x'_i=x_{i+b}\), \(u'=u+b\), \(t'=t\) preserve \(G\), since the two translations by \(b\) cancel. Choosing \(b=i+j\) carries data coordinate \(i\) to \(j\). This is signed transitivity, not ordinary permutation transitivity. In fact, taking \(g(x)=x_0\) gives all \(N\) data coordinates in one essential orbit but degree only \(1+m+(m\bmod 2)\): for \(S=\{0\}\), the sum above has exactly one nonzero term for every \(B\). Thus a degree lower bound linear in orbit size cannot close the argument.

**Lean evidence.** The two independently accepted lemmas on either side of the timeout were, with the helpers from Turn 5:

```lean
private theorem route_flat_data {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (p : Cube J → Equiv.Perm I)
    (hu : ∀ (i : I) (j : Fintype (Cube J)) (g : I → ℝ),
      @average _ j (fun u => g ((p u).symm i)) = average g) (i : I) :
    fourierCoeff (route f p) {Sum.inl i} = (Fintype.card I : ℝ)⁻¹ * singletonSum f := by
  calc
    _ = average (fun u => fourierCoeff f {(p u).symm i}) := route_data f p i
    _ = average (fun k : I => fourierCoeff f {k}) := hu i _ (fun k => fourierCoeff f {k})
    _ = _ := rfl

private theorem addr_average {M : Type*} [Fintype M] (i : Cube M) (g : Cube M → ℝ) :
    average (fun u : Cube (Option M) => g ((shift (delta u)).symm i)) = average g := by
  calc
    _ = average (fun z : Cube M × Bool => g z.1) :=
      avg_equiv (addrEquiv i) (fun z : Cube M × Bool => g z.1)
    _ = average (fun _ : Bool => average g) := avg_pair (fun j (_ : Bool) => g j)
    _ = _ := avg_const (average g)
```

The failed wrapper transports the second identity between `Fintype` instances for use in the first. The independent Turn 5 proofs of `route_coeff`, `route_address`, `gadget_degree`, `gadget_antipodal`, `move_twice`, `move_preserves`, `move_transitive`, `pad_coeff`, `pad_degree`, and `pad_sum` did not report errors.

**What remains mathematically.** Suppose a strict antipodal Boolean seed has arity \(n\), degree \(d\ge1\), and \(L>\sqrt d\). Its \(k\)-fold disjoint composition has \(L_k=L^k\): in the outer Fourier expansion, correlation with a leaf kills terms missing its block by the leaf’s zero mean, and kills terms containing another block by that block’s zero mean and independence. Only the matching outer singleton survives. Substitution multiplies degree by at most \(d\) per stage, and antipodality is preserved. Pad to \(N=2^m\), \(m=\lceil k\log_2 n\rceil\); unused coordinates change neither degree nor singleton sum.

A uniform bound \(N|\widehat G(\{i\})|\le A\sqrt{\deg G}(1+m)^b\) just for the resulting gates would imply
\[
(L/\sqrt d)^k\le A(1+m)^b\sqrt{m+2},
\]
which is impossible since \(m=O(k)\). This would exclude every strict antipodal seed. For general \(f\), the antipodal lift \(t f(tx)\) preserves the data singletons, adds \(|\mathbb E f|\) after an address reflection, and has degree at most \(d+1\). Excluding strict seeds would therefore give \(L(f)\le\sqrt{d+1}\le\sqrt{2d}\) for \(d\ge1\); degree zero has no nonzero singletons.

The missing step is the **one-orbit inequality itself**, not equalization or amplification. I obtained neither that inequality nor a gate violating it.
