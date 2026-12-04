Neither `answer_P` nor `answer_notP` is proved. The target is equivalently boundedness of K = sup √k W_k/(dρ), where g=sgn₀(p) vanishes on ties, ρ=E[g²]>0 and W_k=Σ_{|S|≥k} ĝ(S)². Finite K gives P with C=2K: remove ties by a positive constant shift, then I=Σₖ₌₁ⁿ W_k≤2Kd√n. Turn 5 compiled `wtRemoveTies`, `wtInfluenceTails`, `wtFromTail`, `wtP_of_ternary`. Conversely P with nonnegative C gives K≤9√2 C/4 (`fhTernaryTailOfP`, turn 16). Since W_k≤ρ and I≤n, divergent tail witnesses need k/d²→∞; divergent direct witnesses need d=o(√n).

**New exclusion (paper): permutation-invariant Gaussian covariance.** For every centered Gaussian degree-≤d multilinear polynomial with permutation-invariant covariance, E I(sgn p)≤d√n+2√(nd)+8d+8. This excludes divergence in expectation, not rare individual samples. For d>n/4 use I≤n. Otherwise factor p(S)=⟨G,F(S)⟩ on subsets S. On central layers n/4≤s≤3n/4, decompose F into lifts of harmonic j-set arrays H_j(s), polynomial in s of degree ≤d−j. Specifically, decomposing the level-k coefficients into lifts of h_kj gives H_j(t)=Σₖ binom(t−j,k−j)h_kj. The up/down commutator DU−UD=(n−2j)I gives orthogonality and the uniform-layer squared lift factor w_j(s)=binom(n−2j,s−j)/binom(n,s). Thus R_s=(√w_j(s) H_j(s))_j has squared norm v_s. Conditioning on an immediate extension gives edge covariance ⟨R_s,Λ_s R_{s+1}⟩, with Λ_j=√[(1−j/(s+1))(1−j/(n−s))]. Invariance makes these averages the variances and covariance of each edge.

For v_s>0, Gaussian disagreement is angle/π. Replacing the edge coupling by the ordinary angle between R_s and R_{s+1} costs ≤2√(d/n) on central edges. Freeze only the lift weights at m=⌊n/2⌋, obtaining the vector polynomial Q(t)=(√w_j(m) H_j(t))_j. The product formula for w_j(s)/w_j(m) bounds angle(R_s,Q(s))/π by 16d(s−n/2)²/n², independent of how small v_s is. Gaussian projection of Q has at most d sign changes across central integer intervals by root counting; hence the sum of its normalized angles is ≤d. Edge weights n Pr[B=s], B∼Bin(n−1,1/2), peak at ≤√n (`blockCentral_bounds`). The four costs are respectively d√n for polynomial crossings, 2√(nd) for coupling, 8d for freezing, and 8 for noncentral edges, using E[(B−n/2)²+(B+1−n/2)²]=n/2. Zero variances also pose no expectation loophole: add one shared independent Gaussian constant εZ and let ε↓0. Zero–zero edges never disagree; on mixed edges the limiting disagreement is 1/2, as with the prescribed tie sign. The obstruction to P is Gaussianity: randomly permuting a tie-free rank-one witness Zp preserves its influence but generally yields a non-Gaussian mixture. Matching its symmetrized covariance does not preserve sign disagreements.

**First-hit reduction.** Randomly order all XOR translations, independently sign each, and return the first active signed value. For displacement t let e be one-way exit mass, o opposition mass and R_t=E[g(X)g(X+t)]. Uniformity of the first hit in the union gives D_t=(e+o)/(ρ+e), while ρ−R_t=e+2o. Verified `fh_first_hit_scalar` gives 9ρD_t≥4(ρ−R_t). Hash into 2k buckets; flipping one bucket has expected character multiplier (1−1/k)^|S|≤1/2 above level k−1. Extract a witness; bucket powers cancel in pairs and priority is implemented by ca+b with c dominating on hits. No lower cutoff on ρ. Retained turn-16 source (helpers absent from supplied library):
```lean
theorem fhWalshWitness {n d k : ℕ} (hk : 1 ≤ k) (p : MvPolynomial (Fin n) ℝ)
    (hp : IsMultilinear p) (hd : p.totalDegree ≤ d) (hv : ∃ y, polynomialValue p y ≠ 0) :
    let g := fun y => vcG (polynomialValue p y)
    ∃ q : MvPolynomial (Fin (2*k)) ℝ, IsMultilinear q ∧ q.totalDegree ≤ min d (2*k) ∧
      2*((2*k : ℕ) : ℝ)*fhWalshTail g k ≤
        9*fhMean (fun y => (g y)^2)*averageSensitivity (polynomialThreshold q) := by
  classical
  let m := 2*k
  let N := Fintype.card (Cube n)
  letI : Nonempty (Fin m) := ⟨⟨0, by dsimp [m]; omega⟩⟩
  letI : Nonempty (Cube n ≃ Fin N) := ⟨Fintype.equivFin (Cube n)⟩
  let v := polynomialValue p
  let g (y : Cube n) := vcG (v y)
  let ρ := fhMean (fun y => (g y)^2)
  let R (h : Fin n → Fin m) (j : Fin m) := fhMean (fun y => g y * g (fhShift (fhHashStep j h) y))
  let F (h : Fin n → Fin m) (π : Cube n ≃ Fin N) (σ : Cube n → Bool) :=
    fhCompleted v hv h π σ
  obtain ⟨h, π, σ, hw⟩ := fhExtractWitness ρ (fhWalshTail g k) R F
    (fun j => (fhHashedTail g hk j).2) (fun h j x => fhEdgeLoss v hv h x j)
  obtain ⟨q, hq, hqd, hF⟩ := fhCompletedPTF p hp hd hv h π σ
  refine ⟨q, hq, hqd, ?_⟩
  rw [hF]
  exact hw
```
Turn 18 compiled `fhCenteredFirstHitIdentity`, `fhFirstHitProjection`; un-hashed specialization on paper gives ĝ(S)²≤ρ(2−ρ) E[F̂(S)²], so Boolean tail bounds suffice within factor two. Turn 19's XOR expansion stopped at unknown `rfl_from_assumptions` in `fhXorTwice`.

**Near-two pivot fibers (paper).** Fix a top monomial of degree d, coefficient c, pivot signs x, remaining signs y. Let s(y) count hits. If E s=2 and δ=Pr[s=1]<1/64, then ρ=2^{1−d} and W_k/ρ≤8d/√k+10δ, improved to 8/√k+10δ for k>12d. Every fiber hits; α=Pr[s>2]≤δ and E[s·1_bad]=2α+δ. The signed weights w=(∏x_j)p/(2ᵈc) sum to one; pivot moments A_i=Σw x_i and M_ij=Σw x_ix_j have degrees ≤1 and ≤2. Two-atom interpolation gives (1−A_i²)[(A_j+σM_ij)²−(1+σA_i)²]=0 globally: degree ≤6 and failure mass <2⁻⁶.

If all A_i have ≤10 slopes, freeze ≤10d bits; on each slice a pinned hit or two degree-≤2 sign graphs give a decoder of degree ≤12d including slice indicators. Otherwise choose A_i with >10 slopes. Cube-ring cancellation LR=0⇒R=0 for affine L with >2 deg R slopes follows from the weighted raising operator on the top level and the inclusion commutator. Cancel 1±A_i to obtain A_j M_ij=A_i and (A_j²−1)(A_j²−A_i²)=0. For >6 slopes further cancellation gives A_j=±A_i; otherwise freeze its slopes, forcing A_j²=1. Two disjoint affine-coordinate graphs suffice; only b_σ=sgn₀(1+σA_i) needs truncation. Random signed hashing into 2r buckets and the bounded-unate first-level estimate give W_r(b_σ)≤2√2/√r. In both cases the decoder D agrees off bad fibers, with ‖g−D‖²≤5ρδ.

Earlier sparse bounds: b=2ᵈρ≥1 at actual degree; b≤2−ε gives Oε(d) live bits, b≤3/2 gives ≤24d−8, b<5/4 forces b=1. Exactly two hits give flux B/ρ≤max(13d−2,2d−1+√(n−d)). `vcTotalFlux` yields 40√(n(r+log(2/ρ))), but gated pair sums have b=4 and r≥2m despite B/ρ≤gate_count+2√m. Clique bound I²≤nω stalls on complete quadratic interaction graphs. Five-bit quadratic: ρ=3/8, B/ρ=13/3, cascade score 23/10, level-2,4 energies 11/32,1/32. Full-rank parity substitutions cannot improve 23/(20√5) (`ptFiveOptimal`, `ptOriginalAttains`); caps 2k,2k+1 give raw maxima 46k,46k+12. `dyTreeBlockLoss` plus binomial smoothing suggests O(n⁻¹ᐟ²) dyadic-tree crossings, paper only.

Other partial bounds: k symmetric size-m blocks suffice for m≥d²k³; independent additive symmetric scores give 256d²√n, disjoint weighted affine squares 9793√n. Overlap breaks independence. Rank-one square plus affine ≤8√n and two such blocks with arbitrary cross-matrix ≤8(√n+√m) compiled. Local diagonal-completion rank r gives 134√(|J|max(1,r)), but Cauchy off-diagonals force r≥⌊|J|/2⌋. `pm_all_deletions`, `pm_perm_centered_rectangle` retain energy, not endpoint-width control.

Priority: for δ≫d/√k bound the high-degree projection of g−D rather than charging all exceptional mass. Other fiber densities remain open. Alternatively work directly on Boolean completions at k≫d². Optimizing invariant Gaussian variance profiles or the first-hit constant does not address the remaining gap.