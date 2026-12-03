REPORT:

Neither `answer_P` nor `answer_notP` is established. The finite-extension argument does establish that **collapse is invariant under every fixed finite field extension**, without assuming any bound on degrees arising from specialization. Turn 6 contains the dependency-complete proof and reported no errors in its new declarations, including:

```lean
theorem finite_extension_collapse_iff (F E : Type) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] : VP E = VNP E ↔ VP F = VNP F :=
  collapse_iff_of_basis (Module.finBasis F E)
```

**Circuit bound.** For a basis \(b_1,\ldots,b_d\) of \(E/F\), `computes_allCoords` puts all \(d\) coefficient-coordinate polynomials of an \(s\)-gate output into a **single** legal \(F\)-circuit of size at most \(7s(d+1)^3\). Write \(c_i\) for coefficientwise projection onto coordinate \(i\). For a product gate,
\[
c_i(pq)=\sum_{j,k} C\!\left(c_i(b_jb_k)\right)c_j(p)c_k(q).
\]
Each summand costs three gates before accumulation: one constant and two products. Starting each sum at zero, the nested sums cost at most \(1+d(2+4d)\) gates per output coordinate. Constants, variables and additions cost at most \(d,3d,d\) gates respectively for *all* coordinates. Processing the source gates in order preserves all earlier coordinates, so repeated references do not duplicate predecessor circuits.

**Why collapse transfers both ways.** Boolean evaluation fixes the basis scalars and commutes with mapping \(F\)-coefficients into \(E\). Applying it to \(p=\sum_i C(b_i)\operatorname{map}(c_i(p))\) and using uniqueness of coordinates shows that it commutes with each \(c_i\); additivity gives `polyCoord_bitSum` for the whole Boolean sum. Coordinate projection cannot increase total degree, and every nonzero coefficient is nonzero in some coordinate.

- If \(E\) collapses, base-change an \(F\)-VNP family and its verifier to \(E\). Its output now has VP circuits over \(E\). Choose \(i\) with \(c_i(1)\ne0\). For any \(F\)-polynomial \(p\), coordinate \(i\) of its base change is \(C(c_i(1))p\). The shared simulation followed by one inverse-constant gate and one product recovers \(p\) over \(F\).
- If \(F\) collapses, each coordinate of an \(E\)-VNP family is in \(F\)-VNP, using the corresponding coordinate verifier and the **same witness arity**. Hence each coordinate is in \(F\)-VP. Take the maximum of the finitely many VP exponents. With a common gate bound \(s\), copy the \(d\) circuits over \(E\), multiply each output by its basis scalar, and sum: at most \(1+d(s+3)\) gates. The common coordinate degree bound also bounds the assembled polynomial’s degree.

**Four-element case.** Turn 7 reported no error through `quad_simulation` and `quad_descend`. Given a basis \(1,w\) with \(w^2=w+1\), the two product coordinates are \(ac+bd\) and \(ad+bc+bd\). Four products and three additions suffice because both outputs reuse \(bd\). Variables, constants and additions each need at most two gates, giving **\(7s\) gates for both outputs together**. For a four-element field over \(\mathbb F_2\), choose \(w\) outside the base field. Then \(1,w\) are independent and their four scalar combinations exhaust the field. Since \(w^4=w\) and \(w\ne0,1\), factoring \(w^4-w\) gives \(w^2+w+1=0\), as required in characteristic two.

**Verification limits.** Turn 6 exited 1 on the supplied prefix’s unqualified `coeff d p` errors and downstream goals; its proof uses `vp_subset_vnp`, not the failing characteristic-two declarations. There was no clean whole-file run or axiom audit. Turn 7 additionally failed in `fourElement_basis` when `simpa` did not transport \(2=0\) to \(E\), so the concrete four-element corollaries are not certified. An untested replacement for that step is:

```lean
    have h2 : (2 : E) = 0 := by
      calc
        (2 : E) = 1 + 1 := by ring
        _ = φ ((1 : ZMod 2) + 1) := by rw [map_add, map_one]
        _ = φ 0 := congrArg φ (show (1 : ZMod 2) + 1 = 0 by decide)
        _ = 0 := map_zero φ
```

The gate bound applies index by index when \(E\) varies, and remains polynomial if both \(s(n)\) and \(d(n)\) are polynomially bounded. Specialization supplies no such degree bound. Thus this line transfers a collapse or separation across fixed finite extensions, but supplies neither one to transfer.
