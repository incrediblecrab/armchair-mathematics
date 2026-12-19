**I don’t know an explicit counterexample from the pre-paper literature.** Three classical constructions give useful checks on the proposed searches. In particular, the seven-variable hook test needs only **84 distinct nonzero rational evaluations**, rather than 100, for a conclusive negative result in that block.

1. **Six and seven multilinear rows: Young branching and set-partition orbits.** Let \(a_k\) be the normalized alternator on the first \(k\) boxes. The branching rule gives
   \[
   \operatorname{Ind}_{S_4}^{S_5}\mathrm{sgn}
   =S^{(2,1,1,1)}\oplus\mathrm{sgn},
   \]
   so \(a_4-a_5\) selects exactly one multiplicity space for the desired hook. There is an independent size check: assignments of \(d\) row labels using exactly \(k\) boxes have one orbit per set partition into \(k\) blocks, with stabilizer \(S_{5-k}\). Since the hook is the sign twist of the standard representation, its stabilizer-fixed dimensions are \(1,4,4\) for \(k=3,4,5\), and zero otherwise. Thus the projected source dimension is \(b_d={d\brace3}+4{d\brace4}+4{d\brace5}\). This gives \(b_6=410\) and \(\sum_{s=1}^6\binom6s b_{6-s}=584\), confirming both proposed dimensions. On seven rows, the row swap must act on the **deleted-subset labels** of the target as well as on the surviving assignments; otherwise the minus-space restriction need not represent the operator.

2. **\(G(3,4)\), linear in \(y\): Solomon’s theorem on invariant differential forms.** Identify \(y_i\) with \(dx_i\); in \(y\)-degree one there is no distinction between symmetric and exterior variables. Put \(p_s=\sum_i x_i^s\) and \(A=\mathbb Q[x_1,\ldots,x_4]/(p_3,p_6,p_9,p_{12})\). Solomon’s theorem gives the classical diagonal coinvariant piece as
   \[
   \Omega_A^1=\left(\bigoplus_i A\,dx_i\right)\Big/\sum_{k=1}^4 A\,dp_{3k}.
   \]
   This gives a classical rank baseline independent of the differential stack. In residue \(r=(0,1,2,2)\), set \(z_i=x_i^3\) and let \(C\) be the ordinary \(S_4\) coinvariant algebra in the \(z_i\). After factoring out the residue monomials, the four Jacobian columns are
   \[
   (z_1^{k-1},z_2^k,z_3^k,z_4^k)^{\mathsf T},\qquad 1\le k\le4,
   \]
   mapping \(\bigoplus_{k=1}^4 C_{B-k}\) to \(C_{B-1}\oplus C_B^3\). The first exponent differs because the \(dx_1\) component needs an \(x_1^2\) factor to have residue zero. Subtract \(\dim C_B\) from the cokernel dimension to remove the one-row polarizations. The swap \(3\leftrightarrow4\) preserves the residue, so its two eigenspaces can also be tested separately for the proposed first-order obstruction.

3. **\(S_7\) hook: Hivert–Thiéry’s rational Steenrod operators and the classical hook formula.** The key distinction is that the two generators suffice for formal nonzero \(q\), **not** at \(q=0\). There they become multiplication by \(p_1,p_2\). These are coprime, so in the projected space \(p_1R_{10}\cap p_2R_9=p_1p_2R_8\): the Young projector commutes with both multiplications. The principally specialized hook formula gives \(\dim R_8=27\), hence the two-generator matrix has rank \(66+44-27=83\) at zero, not the full classical hit rank \(98\). Consequently every \(99\)-minor is divisible by \(q^{99-83}=q^{16}\). After removing that factor its degree is at most \(83\), proving the 84-evaluation criterion above. Conversely, a single nonzero maximal minor modulo a prime at one evaluation would certify the requested formal loss.

These are classical baselines and certificate criteria; none of the rank counts above is itself a rank jump.
