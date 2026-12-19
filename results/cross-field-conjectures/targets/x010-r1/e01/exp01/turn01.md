REPORT:

**All nine tests give \(L_S(P,\rho)=s_W(P,\rho)=7/400\).** The double root disappears, but a different, rational six-site dictionary design attains the same value. The proposed counterexample mechanism is dead for this family throughout \(15/8\le \rho<2\), not just at the three sampled rates.

Work before \(T\), and write
\[
a=-1/8,\quad k=25/16,\quad c=7/128,\quad d=c/k=7/200,\quad
b=\frac{\rho d}{\rho-1},\quad R=15/8.
\]
Put \(X_s=(s,ks-c)\), \(L=(l,l+1)\), \(V=(R,R+1)\), and \(H=X_a\). Applying \(T\) to the sites preserves (2.1) and maps the dictionary to the transformed dictionary, since \(T\Lambda=\Lambda T\).

**Dictionary computation.** The full dictionary has ten distinct points in each test. Its abscissae, listed by side, are:

| Side | Dictionary abscissae |
|---|---|
| \(LV\), upper contact | \(l,0,R\) |
| \(HV\), lower contact | \(a,0,\eta,d,b,R\) |
| \(LH\) | \(l,\xi,\zeta,a\) |

Here \(\eta\) is the unique root of \(K_L(X_s)=0\) in \((0,d)\); \(\xi\) is the \(v=0\) crossing on \(LH\); and \(\zeta\) is the unique root of \(K_V=0\) on that side in \((\xi,a)\). To check the enumeration, on a side \(v=mu+e\) every incident-vertex leaf polynomial factors as \((u-h_u)((\rho-1)mu+\rho e)\). The opposite-vertex polynomial on the upper side has negative discriminant and positive leading coefficient, so \(C:=K_H(L)>0\). On the lower side the opposite-vertex polynomial has signs \(-,-,+\) at \(a,0,d\) and opens upward. On \(LH\) it has signs \(-,-,+\) at \(l,\xi,a\) and opens downward; there is no tangency there since \(\rho v-mu\) is negative at both endpoints.

**Exact feasibility certificate.** First use just \(L,X_a,X_d,X_b\). Set \(\Delta=1+l-kl+c\), and take masses \(p_i=m_i/\Delta\), where
\[
m_L=c,\qquad
m_a=\frac{d(b-l)(1+l)}{(d-a)(b-a)},\qquad
m_d=\frac{C}{d-a},\qquad
m_b=\frac{d(a-l)(1+l)}{(b-a)(b-d)}.
\]
All are positive. Substitution gives
\[
\sum_i m_i(1,u_i,v_i,u_iv_i,u_i^2)
=\Delta(1,0,0,0,-dl).
\]
Write \(H_s=\rho c-k(\rho-1)s\). The conductances are
\[
J_{L,X_s}=\frac{p_sH_s}{\Delta}\quad(s=a,d,b),\qquad
J_{X_a,X_d}=\frac{p_d d(1+l)}{\Delta(d-a)},\qquad
J_{X_a,X_b}=\frac{p_b b}{b-a},
\]
with all others zero. These are nonnegative, with \(H_b=0\). The first formula balances the \((k,-1)\) projection at each lower site, and the last two balance horizontal force at \(X_d,X_b\). At \(L\), the normal balance follows by centring, and the horizontal balance is exactly
\[
\Delta\sum_s J_{L,X_s}(l-s)
=\sum_i p_i(ku_i-\rho v_i)(l-u_i)
=-kE[u^2]=cl=\Delta p_Ll.
\]
The remaining balance at \(X_a\) follows by summation.

**Score and upper bound.** For any design, in pre-\(T\) coordinates,
\[
0\le E[(1+u-v)(v-ku+c)]=c-k(A+B),
\]
where \(A,B\) are the **transformed** moments. Thus \(\min(A,B)\le d/2\), and the four-site design, supported on the two contact lines, has \(A+B=d\) and \(A=-dl\).

Now mix it with the vertical-axis dictionary design on \((0,-c),(0,1)\), with respective masses \(1/(1+c),c/(1+c)\) and conductance \(\rho c/(1+c)^2\). This design has \((A,B)=(0,d)\). Give the four-site design weight \(-1/(2l)\): respectively \(8/15,2/3,8/9\) for the three proposed \(l\)'s. The mixture satisfies (2.1) and has **\(A=B=d/2=7/400\)** in every test.
