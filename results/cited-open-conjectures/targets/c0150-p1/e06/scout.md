I don’t know a certified counterexample to Conjecture 2.11. The strongest lead I see is an **exact obstruction for the binary-tree seed**: `UUVV` and `UVUV` cannot have equal stable specializations unless the two rooted gadgets already have identical color-conditioned contributions. That narrows hypothesis 2 without assuming anything about the conjecture.

1. **Perfect matchings: Stanley’s edge-subset expansion and the corona family.** Stanley’s 1995 paper *A symmetric function generalization of the chromatic polynomial of a graph* gives the power-sum expansion. Substituting \(p_j=(1-q^j)^{-1}\) gives an independent exact certificate for any residue hit:
   \[
   D_nF_T=\sum_{S\subseteq E(T)}(-1)^{|S|}
      \frac{D_n}{\prod_{C\in\operatorname{comp}(V,S)}(1-q^{|C|})},
   \qquad F_T=\operatorname{ps}(X_T).
   \]
   Each quotient is a polynomial: for every \(d\), at most \(\lfloor n/d\rfloor\) component sizes are divisible by \(d\). One bookkeeping point: the two attachment-independent subfamilies in the hypothesis **overlap at \(S=M\)**, the matching itself. A useful test family is the classical **corona** \(H\circ K_1\) of Frucht and Harary: put all incidences at one endpoint of each pair. Summing out the pendant leaf at a core vertex of color \(i\) gives the exact effective weight \(q^i((1-q)^{-1}-q^i)\). This checks the matching-expansion and gadget-lift implementations against each other on every quotient \(H\).

2. **Binary arrangements: forest \(P\)-partitions and a Gram determinant.** Stanley’s \(P\)-partition method gives the source-free module factor explicitly. If the external parent has color \(c\), the module has order \(m\), and \(h_v\) is the subtree size at \(v\), the factor is \(q^{mc+\sum_v h_v}/\prod_v(1-q^{h_v})\): each outward edge has an independent positive color increment. For the *full* invariant, the useful older technique is reflection positivity for weighted graph homomorphisms (Freedman–Lovász–Schrijver). Here is its application to this seed. Fix \(0<q<1\), let \(u(i),v(i)\) be the contributions of quartets \(U,V\) with external parent color \(i\), and write \(\langle a,b\rangle_c=\sum_{i\ne c}q^i a(i)b(i)\). Conditional on top color \(c\), the difference `UUVV` minus `UVUV`, including the top vertex weight, is exactly
   \[
   q^c\bigl(\langle u,u\rangle_c\langle v,v\rangle_c-\langle u,v\rangle_c^2\bigr).
   \]
   There is no cancellation between top colors. Moreover, a rooted branch message is \(H_R(q^i)\), where \(H_R(z)=F_R-z\prod_B H_B(z)\) over the child branches \(B\). Its leading coefficient is \((-1)^{|R|}\), so **distinct equal-order message polynomials cannot be proportional** on the infinitely many permitted colors. Applying the same determinant one level down to `AABB` versus `ABAB` shows that distinct \(A,B\) messages give strictly different quartet messages, hence a strict top inequality. Thus the first exact test for this seed is simply \(H_A(z)=H_B(z)\), not a 63–95 vertex comparison. This argument is specific to the seed, not all arrangements sharing its three-slot counts.

3. **Three-color cores: rooted products and stable partitions.** Godsil and McKay’s **rooted product** is precisely the lift in hypothesis 3; its spectral results do not imply chromatic equality. For finding the core buckets, Stanley’s stable-partition interpretation suggests an independent exact histogram that needs no enumeration of labeled colorings. Fix the independent set \(I\) receiving color \(x\). Each component \(C\) of \(H-I\) has just two choices for its remaining colors. If its bipartition sizes are \(a_C,b_C\), then
   \[
   X_H(x,y,z)=\sum_{I\ \mathrm{independent}}x^{|I|}
       \prod_{C\in\operatorname{comp}(H-I)}
       \bigl(y^{a_C}z^{b_C}+y^{b_C}z^{a_C}\bigr).
   \]
   This gives the requested **three-independent-variable** bucket key, including isolated components. I don’t know a published pair in the specified core orders that I can confidently put in the same bucket, and would not infer one from equality at \((1,q,q^2)\).
