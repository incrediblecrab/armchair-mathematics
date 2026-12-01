{
  "files": [
    {
      "name": "s6-definition-a1",
      "faithful": false,
      "mismatches": [
        "The incidence algebra requires finite P, not merely finite intervals. Möbius inversion takes a strictly monotone rank and additionally requires BoundedOrder P; this also restricts χ and the Chow functions.",
        "The weak rank must be representable as r(t) − r(s) for one element-rank function r : P → ℕ.",
        "rev and sgn accept unrestricted incidence functions and unrestricted r. Outside the paper's degree bound, rev truncates and is not an involution.",
        "χ and the Chow functions return the ambient incidence algebra, not Iρ(P). The generic Chow constructors do not require a kernel; on a nondivisible strict entry, quotient uses an unspecified off-image value of Function.invFun.",
        "The named scalar paperPolynomial specializes to χ; Definition 3.1 names a scalar polynomial for every kernel."
      ]
    },
    {
      "name": "s6-definition-a2",
      "faithful": false,
      "mismatches": [
        "The incidence algebra requires finite P, not merely finite intervals. Möbius inversion takes an auxiliary strictly monotone rank.",
        "The weak rank must be representable as r(t) − r(s) for one element-rank function r : P → ℕ.",
        "rev and sgn accept unrestricted incidence functions and unrestricted r. Outside the paper's degree bound, rev truncates and is not an involution.",
        "χ and the Chow functions return the ambient incidence algebra, not Iρ(P). The generic Chow constructors do not require a kernel; on a nondivisible strict entry, divideXm1 uses an unspecified off-image value of Function.invFun.",
        "The named scalar paperDualChow specializes to χ; Definition 3.1 names a scalar polynomial for every kernel."
      ]
    },
    {
      "name": "s6-definition-a3",
      "faithful": false,
      "mismatches": [
        "The incidence algebra requires finite P, not merely finite intervals. Möbius inversion takes an auxiliary strictly monotone rank.",
        "The weak rank must be representable as r(t) − r(s) for one element-rank function r : P → ℕ.",
        "rev and signTwist accept unrestricted incidence functions and unrestricted r. Outside the paper's degree bound, rev truncates and is not an involution.",
        "χ and the Chow functions return the ambient incidence algebra, not Iρ(P). The generic Chow constructors do not require a kernel; on a nondivisible strict entry p, quotient divides p − p(1) by X−1 rather than requiring exact division of p.",
        "The named scalar polynomial specializes to χ; Definition 3.1 names a scalar polynomial for every kernel."
      ]
    }
  ],
  "notes": "The false verdicts are for an exact match including domains, hypotheses, and codomains. All three are mathematically faithful for the bounded characteristic dual Chow polynomial. More generally, on every genuine kernel their poset and rank representation supports, all three compute the paper's Chow and dual Chow functions interval by interval."
}

**Paper and Lean side by side.** All three supplied namespaces are `PaperChow`. The bar in `κ̄` below denotes the reduced kernel; it matters because the paper inverts **the reduction**, not the original kernel.

| Paper | Lean |
|---|---|
| **§2.1, incidence algebra:** “every closed interval … is finite”; `(ab)ₛₜ = ∑_{s≤w≤t} aₛw bwt`, with diagonal identity `δ`. | All three require `[Fintype P]` and use `carrier := {a \| ∀ s t, ¬ s ≤ t → a s t = 0}`. Thus the matrix identity is `δ`, and matrix multiplication is exactly the interval sum: `convolution` (a1), `entry_mul` (a2), `mulEntry` (a3). a1 bundles a `Subalgebra`; a2/a3 bundle a `Subring`. At `Pol := Polynomial ℤ` these describe the same supported matrices and operations. |
| **§2.1, zeta and Möbius:** `ζₛₜ = 1` for `s ≤ t`; `μ = ζ⁻¹`. No weak rank is needed. | **a1:** `table fun _ _ => 1`, then `↑((zetaUnit r hr)⁻¹)`. **a2:** `onIntervals fun _ _ => 1`, then `muZ := invOne r hr zeta`. **a3:** `tab fun _ _ => 1`, then `↑(zetaUnit r hr)⁻¹`. Each `mobius_inverse` gives **both** inverse identities. Computing over `ℤ` and lifting by `C` gives the same polynomial-valued `μ`. The rank is used to construct the inverse, not to change its value; a1 also uses `r ⊤ + 1` as its nilpotence bound. |
| **§2.2, weak rank:** `ρ : Int(P) → ℤ≥0`, positive on strict intervals, with `ρₛₜ = ρₛw + ρwt`. | All three use `(r : P → ℕ) (hr : StrictMono r)` and the gap `r t - r s`. Every such gap is a weak rank. The converse need not hold on a poset without bounds: take two minima below two maxima and assign the four cover gaps `1,1,1,2`. Interval additivity holds, but no four element ranks have those differences. |
| **§2.2, reversal and kernel:** `deg aₛₜ ≤ ρₛₜ`; on that subalgebra, `(aʳᵉᵛ)ₛₜ(x) = x^ρₛₜ aₛₜ(x⁻¹)`. Definition 2.2 additionally requires `κₛₛ = 1` and `κ⁻¹ = κʳᵉᵛ`. | **a1:** `reversePoly`; **a2:** `revAt`; **a3:** `flip`. Each sums coefficients over `Finset.range (d + 1)`, moving coefficient `i` to `d-i`. This is exactly rank-relative reversal on the paper's domain, including when the actual degree is **less** than `d`. But the argument type is `IA P Pol` or `I P Pol`: for example, `X^(d+1)` maps to zero. None of the generic Chow signatures imposes the three kernel conditions. |
| **Definition 2.8:** `χ = μ · ζʳᵉᵛ = ζ⁻¹ · ζʳᵉᵛ`, hence `χₛₜ = ∑_{s≤w≤t} μₛw x^ρwt`. | **a1:** `weight r 1 (mobius r hr) * rev r (zeta P Pol)`. **a2:** `mobius r hr * rev r zeta`, with `mobius := wt C r 1 (muZ r hr)`. **a3:** `M r hr 1 * rev r (zeta P Pol)`. Weight one is the constant-polynomial lift; `rev_zeta` supplies the power for the **upper** interval `[w,t]`. All three have the correct factor order and establish the degree bound and reverse-inverse identities for `χ`. |
| **§3.1, sign and reverse:** `(aˢᵍⁿ)ₛₜ = (−1)^ρₛₜ aₛₜ`; the new kernel is `(κʳᵉᵛ)ˢᵍⁿ`. | **a1:** `sgn r (rev r κ)`, with `sgn := twist r (-1)`. **a2:** `sgn r (rev r k)`, using `wt (RingHom.id Pol) r (-1)`. **a3:** `signTwist r (rev r κ)`, using `weight r (RingHom.id Pol) (-1)`. The sign multiplies the whole interval entry. None substitutes `−X` into `κ` or reverses the poset. |
| **§2.3, reduction:** `κ̄ₛₛ = −1`; `κ̄ₛₜ = κₛₜ/(x−1)` for `s<t`. Divisibility follows from being a kernel. | All three use `if s = t then -1 else …` on supported pairs. **a1/a2:** `Function.invFun` inverts multiplication by `X−1` on its image; `strict_divisible` and `strict_reduction_exact`, respectively, establish exactness for the dual characteristic kernel. **a3:** `quotient_spec` states `(X-1) * quotient p = p - C (p.eval 1)`; `dualChi_reducible` makes the remainder zero on strict intervals of that kernel. The off-domain behaviors differ, but none changes a valid kernel's reduction. |
| **Definition 2.4:** `H = −(κ̄)⁻¹`, a convolution inverse in `Iρ(P)`. | **a1:** `-((reducedUnit r hr κ)⁻¹.val)`. **a2:** `invOne r hr (-reduced k)`. **a3:** `-((↑(reducedUnit r hr κ)⁻¹) : IA P Pol)`. a2 has **no missing minus**: `(-κ̄)⁻¹ = −(κ̄)⁻¹`. Each `chow_inverse` gives the two-sided identity, not an entrywise reciprocal. |
| **Definition 3.1:** `H*` is the Chow function of `(κʳᵉᵛ)ˢᵍⁿ`; for bounded `P`, `H*ₚ = H*₀̂₁̂`. | All three define `dualChowFunction` by `chow r hr (dualKernel r κ)` (a2 spells the argument `k`). **a1:** `(Hstar r hr).val ⊥ ⊤`, with `Hstar` specialized to `chi`. **a2:** `entry (dualChowFunction r hr (chi r hr)) ⊥ ⊤`. **a3:** `(dualChowFunction r hr (chi r hr)).val ⊥ ⊤`. The general scalar is available by taking the same entry before specializing; only the named wrappers are narrower. |

**Why the scope differences do not change the requested polynomial:** a bounded locally finite poset is finite because `P = [⊥,⊤]`. On it, every paper weak rank is represented by `r(t) = ρ⊥ₜ`, since additivity gives `ρₛₜ = r(t) − r(s)`. The hypothesis `r ⊥ = 0` in the final register equalities is that normalization, not an extra hypothesis of the paper-side polynomial definitions.
