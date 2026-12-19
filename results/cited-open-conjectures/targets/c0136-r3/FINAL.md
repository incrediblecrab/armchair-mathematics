NO COUNTEREXAMPLE CONFIRMED: 4 epochs, 8 sandbox runs.

LOG:
No counterexample: the report’s upper bound can be matched for every g≥2 and prime p≥5. The report proves the bound and supplies two exact genus-22 witnesses. The uniform attainment argument below is a further deduction from the same formula.

Write q=(p−1)/2 and g=kq+r, 0≤r<q. For k≥1 take the labeled integral I=⟨τ_q^k τ_b⟩_g with b=3g−2−k(q−1). It is admissible: b≥2 and kq+b=3g−3+(k+1). Its exact valuation certificate is

p^k I ≡ (−1)^(kq) / [24^r r! (8^q q!)^k] mod p.

The right side is a unit. Thus ν_p(D_g)≥k; for k=0 the lower bound is automatic.

Upper bound (report). Here is the Buryak formula in notation also used to derive the certificate. For n≥2 index the marks from 0, put v_i=(u_i,x_i), s=Σx_i, and sum over orders π starting at 0. For 1≤j<n let A_j=det(Σ_{ℓ<j}v_{π_ℓ},v_{π_j}), B_j=det(v_{π_{j−1}},v_{π_j}), and W_π=(∏_{j=1}^{n−2}x_{π_j})∏_j(A_j/B_j). Set

P_h=Σ_π W_π Σ_{Σd_j=h} ∏_j [A_j^(2d_j)/(4^(d_j)(2d_j+1)!)], with all d_j≥0.

Let M act variablewise by u_i^(2d)↦(−1)^d(2d−1)!! x_i^d and kill odd powers. In stable genus g≥2 the descendant polynomial is F_{g,n}=Σ_{h+c=g} s^(3c−1) M(P_h)/(24^c c!). Indeed P_h has bidegree (2h,2h+n−2) in (u,x), so the moment and the s factor give the required total degree 3g+n−3.

Legendre gives (p−1)ν_p((2d+1)!)≤2d. Consequently p^⌊h/q⌋ P_h has p-integral coefficients after clearing the edge determinants, and also before clearing them: P_h is polynomial. The first edge cancels directly; at any other edge divisor the residues cancel by swapping the adjacent pair. On the divisor the vectors are proportional, so the two prefix arguments exchange and the neighboring edge factors balance, including the interior x factor for a terminal pair. The common determinant denominator is primitive, so polynomial division costs no p-adic precision. Moments have integer multipliers, and ⌊h/q⌋+ν_p(c!)≤⌊g/q⌋. The final division by the primitive s costs nothing since F_{g,n} is polynomial. For n=1 use 1/(24^g g!). Hence ν_p(D_g)≤k.

Derivation of the unit certificate. Set n=k+1 and x_0=1 after fixing the genus. By homogeneity I is the coefficient of x_1^q⋯x_k^q; the omitted exponent is necessarily b. Scale each small mark i>0 by (u_i,x_i)↦(t u_i,t²x_i), leaving mark 0 unchanged. For every order, A_j=−t u_{π_j}+O(t²). Each W_π is regular in t at zero: A_1/B_1=1, and for j>1 the t³ from each B_j is balanced by t from A_j and t² from an interior x. Thus the scaled P_h starts in order at least 2h. Its coefficient of t^(2h) is exactly

Σ_{d_1+⋯+d_k=h} ∏_{i=1}^k [u_i^(2d_i)/(4^(d_i)(2d_i+1)!)].

Indeed this leading inner sum is independent of the order after relabeling by marks, and the constant terms of the W_π sum to 1, not k!. To see the latter, ΣW_π=P_0=s^(n−2): P_0 is polynomial of u-degree zero, and P_0/s is the genus-zero multinomial polynomial for n≥3; for n=2, W=1 directly. At t=0, s=1.

The moment preserves this scaling, since u_i^(2d) and x_i^d have the same weight. Thus M(P_h) has total small-mark degree at least h. The factor s^(3c−1) has constant term 1 and no negative small-mark degrees, even for c=0 since x_0=1. Terms with h>kq cannot contribute to I. For h<kq put j=⌊h/q⌋ and L=k−j≥1. Then c=g−h≤Lq+r<2Lq=L(p−1), so ν_p(c!)<L. The denominator cost is at most j+ν_p(c!)<k; these terms vanish in p^k I mod p. Only h=kq, c=r remains, and only its leading small-mark degree matters. In the displayed leading sum the requested monomial picks exactly d_i=q at every mark. Its contribution is [ (−1)^q (2q−1)!! / (4^q(2q+1)!) ]^k /(24^r r!). Since (2q+1)!=p·2^q q!·(2q−1)!!, this gives the stated residue and proves attainment.

Exact cross-checks. At (g,p)=(22,5), DVV gives ⟨τ₂¹¹τ₅₃⟩=34604854595000535384042637/21588545411419393908929224035532800000000000, scaled residue 3. At (22,7), ⟨τ₃⁷τ₅₀⟩=4631805221679204977743019537/23132067346139361125046638165397229094830080000000, scaled residue 5. At (24,17), Liu–Xu extraction gives ⟨τ₈³τ₄₉⟩=7107750972623910716778667973/1635403895466826106387471229399645374237966667350016000000, scaled residue 13. All three are instances of the uniform certificate.

Retired searches. The genus-24 two- and three-mark screens missed the four-mark witness. The genus-22 factorial-normalized vanishing and cyclic-block arguments ruled out particular excesses; finite-field evaluations alone did not prove polynomial identities. The earlier valuations −6, −10, −12 were for all-ones evaluations, not diagonal integrals. Further excess or deficit screens are unnecessary for this argument. The useful independent audit target is the leading small-mark coefficient above, which is the step extending the report from an upper bound to equality.
