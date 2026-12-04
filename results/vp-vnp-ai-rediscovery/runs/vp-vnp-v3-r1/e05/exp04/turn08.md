REPORT:

Neither `answer_P` nor `answer_notP` was proved. The equality kernel gives a sharp distinction: **fixed extension-field probes with a fixed linear readout need total extension degree at least \(2^r\), yet the same Boolean sum has a circuit with at most \(10r+2\) gates over every field.**

**Compression relative to uses.** Let \(\Omega=\{0,1\}^r\), with pointwise multiplication on \(F^\Omega\) and pairing \(\langle u,c\rangle=\sum_e u(e)c(e)\). At each gate \(g\), form a forward space \(R_g\): use the span of the all-ones table for a free variable or constant, the span of the corresponding bit table for a witness variable, \(R_i+R_j\) for addition, and the span of all \(ab\) with \(a\in R_i,b\in R_j\) for multiplication. These spaces contain every **coefficient table** of the gate polynomial in the free variables. This follows by induction: coefficients add at a sum, and each product coefficient is a sum of pointwise products of predecessor coefficients. Thus the construction applies to formal polynomials even over finite fields.

Propagate context spaces \(C_g\) backward, starting with the span of \(1\) at the output. At addition, send \(C_g\) to both predecessors. At multiplication, send the span of \(R_j C_g\) to predecessor \(i\) and the span of \(R_i C_g\) to predecessor \(j\). Sum contributions from every use of a shared gate. Put \(Q_g=R_g/(R_g\cap C_g^\perp)\). Multiplication descends to these quotients: if \(u,u'\in R_i\) and \(v,v'\in R_j\) have equal respective classes, then for every \(c\in C_g\),
\[
\langle uv-u'v',c\rangle
=\langle u-u',vc\rangle+\langle v-v',u'c\rangle=0,
\]
because \(vc\in C_i\) and \(u'c\in C_j\). This also covers a gate used as its own sibling. Addition descends because \(C_g\) is contained in both predecessor context spaces.

This gives a **conditional circuit bound**. If every \(Q_g\) has dimension at most \(w\), choose bases and store its coordinates as polynomials in the free variables. A product coordinate is a sum of at most \(w^2\) terms \(c_{kij}a_i b_j\) by bilinearity; an addition coordinate has at most \(2w\) linear terms. Leaf coordinates are constants or scalar multiples of a free variable. All three cases fit \((w+1)^2\) terms of the form \(c\,a\,b\), allowing literal \(1\) and zero padding. Starting from a zero accumulator costs one gate; each term costs at most six, counting three inputs, two multiplications, and an addition. Predecessor coordinates remain available to every later gate. The output quotient has dimension at most one: choose its coordinate to be pairing with \(1\), or emit zero if that functional vanishes. Thus \(s\) gates require at most
\[
s(w+1)\bigl(1+6(w+1)^2\bigr)\le 7s(w+1)^3
\]
scalar gates. This is a nonuniform construction; it does not assert that the spaces or bases can be found efficiently.

**Equality-kernel test.** Write \(K(u,e)=\prod_i(\text{if }e_i\text{ then }u_i\text{ else }1-u_i)\). At a Boolean vector \(u=a\), this is \(\delta_{a,e}\): a differing bit gives a zero factor, and otherwise every factor is one. Hence \(\sum_e K(a,e)K(b,e)=\delta_{a,b}\). At the split between the two whole kernels, each side therefore spans all \(2^r\) delta tables, and their pairing has rank \(2^r\).

Regrouping by bit instead gives the formal polynomial identity
\[
\sum_e K(u,e)K(v,e)=\prod_i\big((1-u_i)(1-v_i)+u_i v_i\big),
\]
by distributing the product of the two-term sums. In the verifier layout that multiplies the two factors for each bit first, a gate inside a bit gadget has reachable tables depending on only one bit, hence rank at most two. At a product-tree gate joining completed gadgets, reachable tables depend only on bits in its block and contexts only on bits outside. Their pairing factors as \((\sum_{\rm inside}u)(\sum_{\rm outside}c)\), hence has rank at most one. For the output circuit, load \(1,-1\) once. Per bit, load \(u_i,v_i\), compute both complements in four gates, form two products and their sum in three, and multiply into the accumulator in one. This gives the stated \(10r+2\) bound, including \(r=0\).

For fixed probes in finite extensions \(E_j/F\), let \(p(a),q(b)\in\prod_j E_j\) be the probe values of the two kernels. Evaluation preserves products. If a fixed \(F\)-linear readout \(L\) is correct, the linear map \(z\mapsto(b\mapsto L(zq(b)))\) sends \(p(a)\) to the \(a\)-th delta vector. It is therefore surjective onto \(F^{\{0,1\}^r}\). Comparing dimensions gives the lower bound, attained by probing at every Boolean assignment over \(F\) itself. The exact Lean proof from turn 5, using `cutKernel_identity` from that turn, was:

```lean
theorem cutKernel_probe_bound {F J : Type} [Field F] [Fintype J]
    (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra F (E j)]
    [∀ j, FiniteDimensional F (E j)] (r : ℕ)
    (p q : (Fin r → Bool) → ∀ j, E j)
    (L : (∀ j, E j) →ₗ[F] F)
    (h : ∀ a b, L (p a * q b) = ∑ e : Fin r → Bool,
      cutKernel (fun i => if a i then (1 : F) else 0) e *
      cutKernel (fun i => if b i then (1 : F) else 0) e) :
    2 ^ r ≤ ∑ j, Module.finrank F (E j) := by
  classical
  let T : (∀ j, E j) →ₗ[F] ((Fin r → Bool) → F) :=
    LinearMap.pi fun b => L.comp (LinearMap.mulRight F (q b))
  have delta (a b : Fin r → Bool) : T (p a) b = if a = b then 1 else 0 := by
    change L (p a * q b) = _
    rw [h, cutKernel_identity]
  have hs : Function.Surjective T := by
    intro v
    refine ⟨∑ a, v a • p a, ?_⟩
    ext b
    simp [map_sum, Finset.sum_apply, Pi.smul_apply, delta, mul_ite]
  have hd := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_pi, Module.finrank_pi_fintype] at hd
  simpa using hd
```

**Verification boundary.** Lean reported no local errors for `layoutAgree_iff`, `layoutAgree_add`, `layoutAgree_mul` (turn 1), `layout_descend_bilinear` (turn 4), `cutKernel_regroup`, `cutKernel_bits`, `cutKernel_identity`, `cutKernel_probe_bound` (turn 5), or `cut_one_bit_factor` and `cut_disjoint_factor` (turn 7). No whole submission compiled cleanly: the supplied l09 prefix failed at `coeff d p`, and l11 failed downstream. Independently, the cubic `Computes` proof remained incomplete: three `CutPay` applications had unresolved implicit pool arguments, and `cut_basis_entry` stopped at interchanging two finite sums and commuting their scalar factors. The cubic bound above is an argument, not a compiled Lean theorem.

The fixed-probe approach is ruled out as a polynomial-cost general simulation. Layout compression remains useful for bounded-rank verifiers, but nothing here bounds the width of a suitable layout for arbitrary VNP verifiers. Conversely, the equality kernel shows exactly why exponential rank at one split is not a lower bound on output circuit size.
