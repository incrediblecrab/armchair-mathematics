# Not every Galois conjugate of a Misiurewicz point is a Misiurewicz point, for the unicritical correspondences (w − c)^q = z^p (arXiv:2612.19584, Question 1.1)

**A question from a complex dynamics paper.** Gabriel Morales and Carlos Siqueira, *Misiurewicz points of algebraic correspondences: existence, arithmetic and transversality*, [arXiv:2612.19584v1](https://arxiv.org/abs/2612.19584v1) (math.DS, December 12, 2026), Question 1.1, page 5.

**Result.** Not every Galois conjugate of a Misiurewicz point is a Misiurewicz point. Counterexamples at (5,4) and at (p, p−1) for every odd p ≥ 7 (Lean); for q = 1 the answer is yes (paper). This answers the first sentence of Question 1.1 only; the second sentence, which asks for a criterion singling out the Misiurewicz points, is not addressed.

**Witness.** (p, q) = (5, 4), ζ = e^{2πi/5}. The tip a = (ζ³ − 1)⁴ ≈ 4.045 + 12.449i of M_{5,4} is a Misiurewicz point; its Galois conjugate a′ = (ζ − 1)⁴ ≈ −1.545 + 1.123i, the image of a under ζ ↦ ζ², is not, because under f_{a′} the critical point has two bounded forward orbits: 0, a′, ζa′, ζa′, … and 0, a′, e, … with e = a′(1 + i(ζ − 1)) [Lean]. For every odd p ≥ 7 the same holds at (p, p − 1) with a = (ζ_p^{(p+1)/2} − 1)^{p−1} and a′ = (ζ_p − 1)^{p−1}, ζ_p = e^{2πi/p}; there the second orbit leaves through e = (2 − ζ_p)a′ [Lean].

**Elementary.** The argument is short and uses only the escape lemma and a trapping disk. For odd p ≥ 11 the negative answer at (p, p − 1) even follows from the paper itself: the tip is a Misiurewicz point by its Theorem A(2), and the conjugate a′ is so small that it lies in the disk of the paper's Corollary 2.1, where every forward orbit of the critical point is bounded (see [Elementary for odd p ≥ 11](#elementary-for-odd-p--11)). The trap argument is needed only at (5, 4), (7, 6) and (9, 8). We found the counterexample stated nowhere (see [Prior work](#prior-work-checked-december-19-2026)); no search proves novelty.

**In plain words.** For the map z ↦ z² + c, a parameter c is a Misiurewicz point when the orbit of the critical point 0 is eventually periodic but not periodic. Such a condition is a system of polynomial equations and inequations with rational coefficients, so every Galois conjugate of a Misiurewicz parameter is again one. Morales and Siqueira study the multivalued maps (w − c)^q = z^p, in which a point has q images, so the critical point has many forward orbits. They call a a Misiurewicz point when exactly one of these orbits is bounded and that orbit is strictly preperiodic. A Galois conjugate a′ of a keeps a strictly preperiodic bounded orbit (their Theorem B(2)), but uniqueness is a matter of inequalities, which field embeddings do not preserve, and the paper asks whether it survives anyway. It does not. At the tip a, the q − 1 images that leave the critical orbit (the exits) are far out and escape to infinity. At the conjugate a′, which is much smaller, a disk around 0 is mapped into itself (every point of it has an image in it), and an exit of the critical orbit lands in that disk, so it starts a second bounded orbit.

## The question

Read from the rendered PDF of arXiv:2612.19584v1.

- **The family** (Section 1.1, page 2): "If p > q ≥ 1, then the unicritical family consists of the multi-valued maps f_c given by z ↦ w, where (w − c)^q = z^p. (1.1)" and "Notice that whenever (w − c)^q = z^p, we say that w is an image of z and z is a preimage of w. If z ≠ 0, then z has precisely q images and if w ≠ c, then w has p preimages. If z is the critical point 0, then it has only one image, the critical value c. […] A sequence of points z_i for which z_{i+1} is an image of z_i is a forward orbit of the correspondence. The orbit is bounded if its points belong to a compact subset of the plane."
- **Definition 1.2** (page 3): "A parameter a ∈ ℂ is a *Misiurewicz point* if, under the correspondence f_a, the critical point 0 has exactly one bounded forward orbit and this orbit is strictly preperiodic: it is eventually periodic, but not periodic."
- **Galois conjugate** (Section 4.2, proof of Theorem B(2), page 15): "let a′ be a Galois conjugate of a, that is, a root of the minimal polynomial of a over ℚ."
- **Question 1.1** (page 5): "Is every Galois conjugate of a Misiurewicz point a Misiurewicz point? More generally, among the parameters for which the critical point has a strictly preperiodic bounded orbit, such as those of Figure 3, is there a criterion, in terms of the equation which the parameter satisfies, which singles out the Misiurewicz points?" It is followed by: "For q = 1 the answer to both questions is positive for a trivial reason: the critical point has a single orbit."
- **Why it is open** (page 5, after Theorem B): "Assertion (2) does not say that a Galois conjugate of a Misiurewicz point is again a Misiurewicz point: its critical point has a strictly preperiodic bounded orbit, but the uniqueness of this orbit is governed by inequalities, which field embeddings do not preserve."
- **Theorem A(2)** (page 3), the tips: "Let ϑ = −1 if p is even, and ϑ = −e^{iπ/p} or ϑ = −e^{−iπ/p} if p is odd. Then, for every solution a of a^{p−q} = (ϑ − 1)^q, the q − 1 points of (1) have modulus greater than R_a. Hence a is a Misiurewicz point of type (1, 1)". The points of (1) are a + e^{2πik/q}(ϑ − 1)a, 0 < k < q, and R_a, the escaping radius, is the largest real t with t^{p/q} = t + |a|.

**The statement proved.** At (p, q) = (5, 4), and at (p, p − 1) for every odd p ≥ 7, there are a Misiurewicz point a and a root a′ of the minimal polynomial of a over ℚ such that a′ is not a Misiurewicz point [Lean]. Hence the first sentence of Question 1.1 has the answer no.

## The counterexample

Let ϑ ≠ 1 be a p-th root of unity and a^{p−q} = (ϑ − 1)^q, so that a^p = a^q(ϑ − 1)^q. The images of a are the w with (w − a)^q = a^p, that is, w = a + ε(ϑ − 1)a with ε^q = 1. The choice ε = 1 gives ϑa; the other q − 1 are the exits a(1 + ε(ϑ − 1)). Since (ϑa)^p = a^p, the point ϑa has the same images as a, among them ϑa itself. So 0, a, ϑa, ϑa, … is a bounded forward orbit of the critical point, strictly preperiodic, and every forward orbit of the critical point runs 0 → a and then stays on {a, ϑa} until it leaves through an exit. (This is the paper's Theorem A(1).)

**Escape.** The paper's Lemma 2.2: if |z| > R_c, every image w of z has |w| − |z| ≥ |z|^{p/q} − |z| − |c| > 0, and every forward orbit of z tends to infinity.

**The tip at (5, 4) is a Misiurewicz point.** Take ϑ = ζ³ = −e^{iπ/5}, a tip. Then |a| = |ζ³ − 1|⁴ = (15 + 5√5)/2 ≈ 13.090, R_a ≈ 14.007, and the three exits have moduli ≈ 24.29, 31.51 and 37.57 [computation]. They escape, so the critical orbit 0, a, ϑa, ϑa, … is the only bounded one. In Lean (`partA`) the exits are shown to have modulus at least 20, and from modulus 20 on, with |c| ≤ 13.5, every step adds at least 6 to the modulus.

**Its conjugate is not.** The minimal polynomial of a over ℚ is X⁴ − 5X³ + 150X² + 500X + 625, with roots (ζ^k − 1)⁴, k = 1, …, 4 [computation]; a′ = (ζ − 1)⁴ is the image of a under the automorphism ζ ↦ ζ² of ℚ(ζ), which sends ζ³ to ζ⁶ = ζ, so it is a Galois conjugate in either sense; that a′ is a root of the minimal polynomial of a over ℚ is in Lean [Lean]. Here |a′| = (15 − 5√5)/2 ≈ 1.910. With ϑ′ = ζ, the orbit 0, a′, ζa′, ζa′, … is bounded and strictly preperiodic (the paper's Theorem B(2) predicts such an orbit). A second one:

- *Trap.* Let D be the closed disk of radius 3 about 0. The four images of z are a′ + i^k u with u⁴ = z⁵, equally spaced on the circle of radius ρ = |z|^{5/4} about a′. One of them makes an angle of at most π/4 with the direction of −a′, so it has |w|² ≤ |a′|² + ρ² − √2|a′|ρ. For |z| ≤ 3 we have ρ ≤ 3^{5/4} ≈ 3.948, and the right side, convex in ρ, is at most max(|a′|², 3.647 + 15.588 − 10.663) ≈ 8.572 < 9 [computation]. So every point of D has an image in D, and choosing such an image at each step gives every point of D a bounded forward orbit. In Lean (`trap`) the same is proved with ρ ≤ 4 and rational bounds on |a′|².
- *Exit.* e = a′(1 + i(ζ − 1)) is an image of a′ other than ζa′, with |e| ≈ 1.323 ≤ 3.
- So 0, a′, e, … continues to a second bounded forward orbit of the critical point, different from the first at its third term. Definition 1.2 asks for exactly one, so a′ is not a Misiurewicz point. No periodicity question arises. The second orbit also differs from the first as a set of points, since it contains e ∉ {0, a′, ζa′}, so the conclusion does not depend on whether orbits are counted as sequences or as sets.

**The family (p, p − 1), odd p ≥ 7.** Here ϑ = ζ_p^{(p+1)/2} = −e^{iπ/p}, so a = (ϑ − 1)^{p−1} is a tip, and a′ = (ζ_p − 1)^{p−1} is its image under ζ_p ↦ ζ_p², an automorphism of ℚ(ζ_p) because p is odd; again a′ is a root of the minimal polynomial of a over ℚ [Lean].

- *Tip.* With δ = |ϑ − 1| = 2cos(π/(2p)), every exit a(1 + ρ(ϑ − 1)), ρ^{p−1} = 1, ρ ≠ 1, satisfies |1 + ρ(ϑ − 1)|(δ − 1) > 1 (`tip_exit`), and that forces escape: from any z with |z| ≥ |a|, |w| ≥ δ|z| − |a| (`tipA`). So the tip is a Misiurewicz point; this is the paper's Theorem A(2), proved again in Lean rather than cited.
- *Conjugate.* |a′| = (2 sin(π/p))^{p−1} < 1. For q ≥ 3 the closed unit disk traps whenever |c| ≤ 1: some q-th root of unity turns the q-th root u of z^p so that the image c + ρu satisfies |c + ρu|² ≤ |c|² + |u|² − |c||u| ≤ 1 (`rot`, `trap`). Since q = p − 1 is even, ε = −1 gives the exit e = a′(1 − (ζ_p − 1)) = (2 − ζ_p)a′, of modulus at most 1. So a′ again has two bounded critical orbits.

### Elementary for odd p ≥ 11

The paper's Corollary 2.1 (page 8) says that M_{p,q} "contains the closed round disk of radius (q/p)^ν(1 − q/p) centered at the origin", ν = q/(p − q), and its proof shows more: for such c "every forward orbit of the critical point is bounded" [paper]. For q ≥ 2 and c ≠ 0 the critical value c has q distinct images, each starting a bounded orbit, so such a c is never a Misiurewicz point [written]. For q = p − 1 the radius is (1 − 1/p)^{p−1}/p. For odd p ≥ 13, 2 sin(π/p) ≤ 2π/p ≤ 1/2 gives |a′| ≤ 2^{−(p−1)} ≤ 1/(ep) ≤ (1 − 1/p)^{p−1}/p [written]; for p = 11, |a′| ≈ 0.0032 against a radius ≈ 0.035, and interval arithmetic certifies the inclusion at every odd 11 ≤ p ≤ 99 and fails it at p = 3, 5, 7 and 9 [computation]. With Theorem A(2) for the tip [paper], this gives the negative answer at (p, p − 1) for every odd p ≥ 11 from the paper alone. The trap argument above is needed only for (5, 4), (7, 6) and (9, 8).

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe), package `misiurewicz_galois`. It proves the negative answer from the definitions, including both sides at each pair: the tip is a Misiurewicz point and its conjugate is not.

**The definitions** (`MisiurewiczGalois/Defs.lean`, fixed before any proof was written):

```lean
def IsImage (p q : ℕ) (c z w : ℂ) : Prop := (w - c) ^ q = z ^ p

def IsCriticalOrbit (p q : ℕ) (c : ℂ) (u : ℕ → ℂ) : Prop :=
  u 0 = 0 ∧ ∀ n, IsImage p q c (u n) (u (n + 1))

def OrbitBounded (u : ℕ → ℂ) : Prop := ∃ R : ℝ, ∀ n, ‖u n‖ ≤ R

def EventuallyPeriodic (u : ℕ → ℂ) : Prop := ∃ l n : ℕ, 0 < n ∧ ∀ j, l ≤ j → u (j + n) = u j

def IsPeriodicSeq (u : ℕ → ℂ) : Prop := ∃ n : ℕ, 0 < n ∧ ∀ j, u (j + n) = u j

def IsMisiurewicz (p q : ℕ) (a : ℂ) : Prop :=
  (∃! u : ℕ → ℂ, IsCriticalOrbit p q a u ∧ OrbitBounded u) ∧
  ∀ u : ℕ → ℂ, IsCriticalOrbit p q a u → OrbitBounded u → EventuallyPeriodic u ∧ ¬ IsPeriodicSeq u
```

- `IsImage` is (1.1). A forward orbit of the critical point is a sequence starting at 0 with each term an image of the previous one; the family has the single critical point 0.
- Bounded means contained in a closed disk about 0, which is the same as lying in a compact subset of ℂ.
- `IsMisiurewicz` is Definition 1.2: exactly one bounded critical orbit, and it is eventually periodic but not periodic from its first term. The proved negative side, `¬ IsMisiurewicz`, comes from two different bounded critical orbits, which violates "exactly one" whatever the convention on periodicity.
- A Galois conjugate a′ of a is stated as `IsIntegral ℚ a` and `aeval a' (minpoly ℚ a) = 0`, the paper's "a root of the minimal polynomial of a over ℚ". Integrality matters: without it `minpoly ℚ a` would be 0 and every number a root. It is proved.

**The main theorems** (`MisiurewiczGalois/Main.lean`):

```lean
theorem question_1_1_negative :
    ¬ ∀ p q : ℕ, q < p → 1 ≤ q → ∀ a a' : ℂ, IsMisiurewicz p q a →
      IsIntegral ℚ a → aeval a' (minpoly ℚ a) = 0 → IsMisiurewicz p q a'

theorem question_1_1_fails (p q : ℕ) (hpq : (p = 5 ∧ q = 4) ∨ (7 ≤ p ∧ Odd p ∧ q = p - 1)) :
    ¬ ∀ a a' : ℂ, IsMisiurewicz p q a → IsIntegral ℚ a → aeval a' (minpoly ℚ a) = 0 →
      IsMisiurewicz p q a'
```

The explicit witnesses (`MisiurewiczGalois/Case54.lean`, `MisiurewiczGalois/Uniform.lean`), with `ζ = Complex.exp (2 * Real.pi * Complex.I / 5)`:

```lean
theorem explicit_counterexample :
    IsIntegral ℚ ((ζ ^ 3 - 1) ^ 4) ∧
    aeval ((ζ - 1) ^ 4) (minpoly ℚ ((ζ ^ 3 - 1) ^ 4)) = 0 ∧
    IsMisiurewicz 5 4 ((ζ ^ 3 - 1) ^ 4) ∧
    ¬ IsMisiurewicz 5 4 ((ζ - 1) ^ 4)

theorem uniform_counterexample (p : ℕ) (hp : 7 ≤ p) (hodd : Odd p) :
    let ζp : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    let a : ℂ := (ζp ^ ((p + 1) / 2) - 1) ^ (p - 1)
    let a' : ℂ := (ζp - 1) ^ (p - 1)
    IsIntegral ℚ a ∧ aeval a' (minpoly ℚ a) = 0 ∧ IsMisiurewicz p (p - 1) a ∧
      ¬ IsMisiurewicz p (p - 1) a'
```

In `uniform_counterexample`, `/ p` is complex division and `p - 1` does not truncate for p ≥ 7; `ζp ^ ((p + 1) / 2) = -exp(iπ/p)` is proved as `theta_eq`.

| Theorem | Module | What it proves |
|---|---|---|
| `Misiurewicz.Case54.explicit_counterexample` | `Case54` | at (5, 4): the tip (ζ³ − 1)⁴ is a Misiurewicz point, (ζ − 1)⁴ is a root of its minimal polynomial over ℚ and is not one |
| `Misiurewicz.Uniform.uniform_tip_misiurewicz` | `Uniform` | for odd p ≥ 7 the tip (ζ_p^{(p+1)/2} − 1)^{p−1} is a Misiurewicz point at (p, p − 1) |
| `Misiurewicz.Uniform.uniform_nonMisiurewicz_conjugate` | `Uniform` | for odd p ≥ 7, (ζ_p − 1)^{p−1} is a Galois conjugate of that tip and is not a Misiurewicz point |
| `Misiurewicz.Uniform.uniform_counterexample` | `Uniform` | the two together |
| `Misiurewicz.question_1_1_negative` | `Main` | not every Galois conjugate of a Misiurewicz point is one, over p > q ≥ 1 |
| `Misiurewicz.question_1_1_negative_54`, `question_1_1_negative_odd`, `question_1_1_fails` | `Main` | the same at each fixed pair (5, 4) and (p, p − 1), p ≥ 7 odd |

**Audit.** `MisiurewiczGalois/Audit.lean` fails the build on `sorryAx` or on any axiom other than the standard three; it checks the eight theorems of the table. No proof uses `native_decide`. One lemma (`tip_exit`) raises `maxHeartbeats`. The package's five modules, concatenated as one file with the intra-package imports removed, compiled in the repository's Lean sandbox (Lean and Mathlib v4.36.0) in run 50554259091 (December 19, 2026), exit 0, the audit printing (the other output is linter warnings: unused alternatives of `first | … | …` and deprecated tactic names):

```
Misiurewicz.Case54.explicit_counterexample depends on: [propext, Classical.choice, Quot.sound]
Misiurewicz.Uniform.uniform_tip_misiurewicz depends on: [propext, Classical.choice, Quot.sound]
Misiurewicz.Uniform.uniform_nonMisiurewicz_conjugate depends on: [propext, Classical.choice, Quot.sound]
Misiurewicz.Uniform.uniform_counterexample depends on: [propext, Classical.choice, Quot.sound]
Misiurewicz.question_1_1_negative depends on: [propext, Classical.choice, Quot.sound]
Misiurewicz.question_1_1_negative_54 depends on: [propext, Classical.choice, Quot.sound]
Misiurewicz.question_1_1_negative_odd depends on: [propext, Classical.choice, Quot.sound]
Misiurewicz.question_1_1_fails depends on: [propext, Classical.choice, Quot.sound]
[exit 0]
```

The package's own Lake build in `lean.The package's own Lake build, with the repository's other Lean, passed in `lean.yml` run 50562579350 (December 19, 2026), its audit printing only the three standard axioms for all eight audited theorems.

**Earlier compilations.** The same definitions and proofs, as two single files with `#print axioms` in place of the audit and all declarations in one namespace, compiled in the same sandbox: the (5, 4) file in run 50543827750 and the family file in run 50548524007, both with `[propext, Classical.choice, Quot.sound]` for every main theorem. The same bytes were compiled again in runs 50550509491 and 50550541530, and again by the independent reviewer in runs 50551666716 and 50551675735. The package modules take their definitions and proof bodies from those files unchanged; only the namespaces (`Misiurewicz.Case54`, `Misiurewicz.Uniform`, so that the two files' helper lemmas of the same name can coexist), the module comments and the place of `question_1_1_negative` (now in `Main`) differ. Three short corollaries in `Main`, `question_1_1_negative_54`, `question_1_1_negative_odd` and the headline `question_1_1_fails`, were added when the package was assembled; they restate the witnesses pair by pair, were not in the reviewed files, and have not had an independent statement review.

**Planted defects.** Three altered copies of the package file were compiled in the same sandbox, and all three failed, as they should. A failing proof shows only that the proof depends on the change; that each altered statement is false comes from the reason given.

- **The other tip** (run 50554269661, exit 1): the last conjunct of `explicit_counterexample` changed to `¬ IsMisiurewicz 5 4 ((ζ ^ 2 - 1) ^ 4)`. Lean rejects the proof (the step that applies `partB` to the changed goal fails, here with a heartbeat timeout while unifying the two statements), and the audit stops the build with "Misiurewicz.Case54.explicit_counterexample depends on sorryAx", as it does for `question_1_1_negative`, `question_1_1_negative_54` and `question_1_1_fails`; the family's theorems keep the three standard axioms. The altered statement is false: ζ² = −e^{−iπ/5}, so (ζ² − 1)⁴ is a tip, a Misiurewicz point by the paper's Theorem A(2) and by the file's own lemma `partA` (Re ζ² = −(1 + √5)/4 lies in [−33/40, −4/5]).
- **The family's tip claimed not Misiurewicz** (run 50554280792, exit 1): `IsMisiurewicz p (p - 1) a` in `uniform_counterexample` changed to `¬ IsMisiurewicz p (p - 1) a`. Lean rejects the proof (`Application type mismatch`), and the audit stops the build with "Misiurewicz.Uniform.uniform_counterexample depends on sorryAx"; the other seven audited theorems keep the three standard axioms. The altered statement is false by `uniform_tip_misiurewicz`, proved in the same file.
- **The headline at q = 1** (run 50557844983, exit 1): `q = p - 1` in the hypothesis of `question_1_1_fails` changed to `q = 1`. Lean rejects the proof (`Type mismatch`), and the audit stops the build with "Misiurewicz.question_1_1_fails depends on sorryAx". The altered statement is false: for q = 1 the answer to Question 1.1 is yes, as the paper notes, since the critical point has a single forward orbit and a Galois conjugate keeps it strictly preperiodic (Theorem B(2)).

Earlier, on the single files, the authoring agent's defects claiming the conjugate Misiurewicz (runs 50543830302 and 50548524034) and the family's tip not Misiurewicz (run 50548523982) failed, and so did the reviewer's own defect claiming the other tip at (5, 4) not Misiurewicz through `partB` (run 50551684602; its theorem depends on `sorryAx`).

## Computations

Supporting evidence on the repository's sandbox workflow, not part of the proof; the scripts are not in the repository.

- **Exact and interval check at (5, 4)** by the independent reviewer, written without reading the authoring agent's scripts (run 50551608334): the minimal polynomial X⁴ − 5X³ + 150X² + 500X + 625 (irreducible, monic, integer), with (ζ³ − 1)⁴ and (ζ − 1)⁴ as exact roots modulo the fifth cyclotomic polynomial; the moduli above; the tip's exits beyond R_a and the radius-3 trap (squared bound ≤ 8.5722 < 9) certified in outward-rounded interval arithmetic for both tips and both non-tip conjugates. An earlier check by a different agent (runs 50542420796 and 50542751038) agreed.
- **Survey** by the same reviewer, over odd p ≤ 23 and 2 ≤ q < p, for conjugates of tips: certified counterexamples at (5, 4) and at every odd 7 ≤ p ≤ 23 with 3 ≤ q < p; none certified for q = 2, nor at (5, 3), where both of its criteria were inconclusive. These further pairs are not in Lean and are not claimed here.
- **Corollary 2.1 inclusion** for q = p − 1 (run 50553046475), as stated above.

## What is not claimed

- **Not every pair (p, q).** The answer is shown to be no at (5, 4) and at (p, p − 1) for odd p ≥ 7. It is not shown to be no for every (p, q) with q ≥ 2. For tips, the answer stays yes for every even p (all solutions of a^{p−q} = (−2)^q are tips, so conjugates of tips are tips) and for p = 3 [written]; for q = 2 and for (5, 3) nothing is established here. A written extension to every odd p ≥ 7 and 3 ≤ q < p (for q < p − 1 it rests on Theorem A(2) for the tip) and grid certificates for (5, 3) and for q = 2 with 13 ≤ p ≤ 25 exist in our notes, but they are not in Lean, the grid certificates do not use directed rounding, and none of it is claimed. Non-tip Misiurewicz points were not studied.
- **Not the second sentence of Question 1.1.** No criterion singling out the Misiurewicz points is proposed.
- **Not new for q = 1, and not new on the tip side.** For q = 1 the answer is yes, as the paper says. That the tips are Misiurewicz points is the paper's Theorem A(2) (and, at (q + 1, q) with q even, Mandap's theorem below); only the failure at the conjugate is new here, as far as we found.
- **Not refereed, and not read by a human.** The proof was checked by independent Claude agents and by Lean, not by peer review or by a person.

## Prior work checked (December 19, 2026)

We found no earlier statement of this counterexample. No search proves novelty.

- **The source.** arXiv lists only v1 of 2612.19584 (December 12, 2026). Its own examples do not contain the counterexample: Example 2.1 compares two families (i is a Misiurewicz point for z² + c but not for (4, 2)), not Galois conjugates; Example 3.1 gives ±1 ± i in (4, 2) and ±3e^{−iπ/3} in (6, 4), whose Galois orbits are again Misiurewicz points; Lemma 4.3 and the proof of Theorem B(2) transport the orbit and say nothing about uniqueness. Figure 3 is a numerical picture for (4, 2) without Galois grouping; we did not check its data for a numerically mixed Galois orbit.
- **Closest work: Marco C. Mandap.** *Explicit minimal Misiurewicz parameters for unicritical correspondences: the (3,2) point and an infinite irreducible family*, Fractonia preprint 01 (version 7, December 9, 2026), in [mrphilo420/fractonia](https://github.com/mrphilo420/fractonia) (Apache-2.0), and *A proof of Siqueira's transversality conjecture for coprime exponents*, [arXiv:2612.14856](https://arxiv.org/abs/2612.14856) (the paper's reference [21]). Preprint 01 studies the set T_{p,q} of all c with c^{p−q} = (ω − 1)^q, ω^p = 1, ω ≠ 1, proves E_{p,q} ⊆ M^min_{p,q} ⊆ T_{p,q} with a one-step escape criterion E, and certifies M^min = T for q = 2, p ≤ 11. Its Theorem 5.2(ii) ("Infinite closed-form irreducible family for (q + 1, q)") proves that for even q the two parameters (−e^{∓iπ/(q+1)} − 1)^q are minimal Misiurewicz points at (q + 1, q): these are our tips (for q = 4, a = (ζ³ − 1)⁴ and its complex conjugate). Our a′ lies in T_{p,q} \ M^min_{p,q}. We read that theorem, its proof and the closing discussion, and searched all six of his manuscripts for strict inclusions and for Galois conjugates: the only strict inclusions stated are E_{p,2} ⊊ T_{p,2} for p ≥ 11, no element of T \ M^min is exhibited for any q, and "conjugate" there always means complex conjugation. He leaves open "Whether M^min_{p,2} = T_{p,2} for p ≥ 13". No later work of his on correspondences was found (arXiv and his public repositories, December 19, 2026).
- **Single-valued maps.** For z^d + c and polynomial families in general, strict preperiodicity of a given type is a system of polynomial equations and inequations over ℚ, so Galois conjugates of Misiurewicz parameters are Misiurewicz parameters of the same type; this is the standard algebraic observation behind work such as A. Epstein, *Integrality and rigidity for postcritically finite polynomials*, [arXiv:1010.2780](https://arxiv.org/abs/1010.2780), and B. Hutz and A. Towsley, *Misiurewicz points for polynomial maps and transversality*, [arXiv:1309.4048](https://arxiv.org/abs/1309.4048) (identifiers checked, contents not re-read). For correspondences the transported orbit stays strictly preperiodic (Theorem B(2)), and the only property that can fail is uniqueness, which is what fails here. We found no source treating correspondences this way.
- **Searches.** arXiv API searches for correspondences with Multibrot, Misiurewicz or unicritical found nothing newer than the paper on this question. Semantic Scholar listed no citing papers; DataCite had no record for the identifier, and a keyword query for Misiurewicz with correspondences or Galois returned only the papers above, their Zenodo copies and work on the quadratic family. GitHub code, issue and repository searches for the identifier, the authors' names and Misiurewicz with Galois conjugate found only feed mirrors and one bibliography entry (SmaniaD/EntropyRealPowers, on a different question). Nothing in 1337isnot1337/solved-conjectures (full tree) or in the-omega-institute/trureturing, whose tree listing is truncated by the API, so absence there is not proof. alphaXiv semantic search returned only the paper and its predecessors. Google Scholar was not searched.

## Credit

The question, the family, Definition 1.2, the tips (Theorem A(2)), the transported orbit (Theorem B(2)), the escape lemma and Corollary 2.1 are due to Gabriel Morales and Carlos Siqueira; the tips at (q + 1, q) for even q were also proved Misiurewicz points by Marco C. Mandap. Claude Opus 5.5 (Anthropic) found the counterexample, the family (p, p − 1) and the Lean proofs. Reviews were made by independent Claude Opus 5.5 (Anthropic) agents: an adversarial check with its own exact computation, two statement reviews of the Lean, and a final independent review that recomputed the witness, recompiled the Lean and made the prior-work search. No human has checked it. The folder was assembled with Claude Opus 5.5 (Anthropic). Not refereed.
