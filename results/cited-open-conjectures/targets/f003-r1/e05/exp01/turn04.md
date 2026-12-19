REPORT:

**The nonlatinity hypothesis holds for every simple \(T=\mathrm{PSL}_2(q)\): no composite-order \(\alpha\in\mathrm{P}\Gamma\mathrm L_2(q)\) has a latin class \(\alpha^T\).** There are no unresolved families within this hypothesis. This excludes a source of counterexamples; it does not settle the finite latin augmentation conjecture.

I computed the complete row at \(\alpha\) for all **166** composite-order \(T\)-classes at \(q=4,5,7,8,9,11,13,16,17,19,23,25,27,32\). Every row had a collision. The projective-line test detected 94; the other 72 required a separate certificate.

| Type of \(\alpha^f\), for \(f\) the field-part order | Character test detected | Test silent, collision verified |
|---|---:|---:|
| Identity | 2 | 0 |
| Split semisimple, nonidentity | 70 | 0 |
| Nonsplit semisimple | 22 | 54 |
| Unipotent, nonidentity | 0 | 18 |

Here is the all-\(q\) argument. Write \(K=\mathbb F_q\), let \(F\) be the field part of \(\alpha\), put \(K_0=K^F=\mathbb F_r\), and let \(p=\operatorname{char}K\). Put \(H=C_{T\langle\alpha\rangle}(\alpha)=C_T(\alpha)\langle\alpha\rangle\). A certificate below means
\[
[a,\alpha]=a\alpha a^{-1}\alpha^{-1}=bhb^{-1},\qquad 1\ne h\in C_T(\alpha),\qquad a,b\in T.
\]
It certifies a collision **for \(\alpha\) itself**: writing \(c=b^{-1}\alpha b\), both \(c\) and \(ch\) belong to \(\alpha^T\), since \(ch\) is the conjugate of \(\alpha\) by \(b^{-1}\alpha(a)\). They give the same output \(c\alpha c^{-1}\).

**Split and identity powers.** For a nonidentity split power, \(H\) preserves the eigenline pair, and \(\alpha\) fixes either both points or neither. Thus \(H\) is intransitive and the character test excludes latinity. If \(\alpha^f=1\), projective Hilbert 90 over finite fields conjugates \(\alpha\) to \(F\): scale a matrix lift to have scalar norm \(1\), then apply matrix Hilbert 90. Its \(r+1\) fixed points form a proper \(H\)-invariant subline, so this case is also detected.

More precisely, for the identity-power case let \(B=\mathrm{PGL}_2(r)\cap T\) in these coordinates and \(R(x)=x^r\). The exact orbit of \(x\) is \(\bigcup_i B R^i(x)\). The subline is one orbit; the degree-two points, when present, are one orbit of size \(r(r-1)\). For degree greater than two, put \(y=Rx,z=R^2x,w=R^3x\). The orbit size is
\[
|B|\,[K_0(\lambda):K_0],\qquad
\lambda=\frac{(w-x)(y-z)}{(w-z)(y-x)}.
\]
Indeed, the projectivity taking \((x,y,z)\) to its \(R^i\)-translate is defined over \(K_0\) exactly when it also takes \(w\) to \(R^iw\), equivalently when \(R^i\lambda=\lambda\). If \(B\) has index two in \(\mathrm{PGL}_2(r)\), then \(f\) is odd; that projectivity has order dividing \(f\), so belongs to \(B\). For example, at \(q=3^9,r=3\) the computed orbit sizes and multiplicities were \(4:1,\ 12:2,\ 36:6,\ 108:180\).

**Nonsplit power.** Identify the projective line with the cyclic group of lines \(\mathbb F_{q^2}^{\times}/K^\times=\mathbb Z/n\), \(n=q+1\). The torus acts by translations. Since \(\alpha\) preserves the eigenline pair of \(\alpha^f\), it has the form \(i\mapsto ki+t\), where \(k=\pm p^j\bmod n\) for field part \(x\mapsto x^{p^j}\). Its \(f\)-th power is a translation, so \(k^f=1\bmod n\). This forces \(f\) odd and \(\gcd(k-1,n)=r+1\): writing \(j=\gcd(j,\log_p q)\ell\), the permitted multiplier is \((-r)^\ell\), which generates the same subgroup as \(-r\).

Here the exact \(H\)-orbits can be found on a smaller cyclic set. Put \(d=\gcd(2,q-1)\) and \(M=dn/(r+1)\). The commuting translations in \(T\) are precisely the multiples of \(M\). On \(\mathbb Z/M\), take the orbits of \(i\mapsto ki+t\), adjoining \(i\mapsto v-i\) if
\[
(k-1)v=-2t\pmod n,\qquad v\equiv\lfloor q/2\rfloor\pmod d
\]
has a solution. Their full preimages modulo \(n\) are exactly the \(H\)-orbits. The second congruence is the square-determinant condition on a torus inverter. This includes the case where \(\alpha^f\) is an involution and the centralizer can contain reflections.

Since \(\alpha\) fixes no point, only transitive \(H\) can escape the test. The orbit description gives \(|C_T(\alpha)|\le 2(r+1)/d\), hence \(|H|\le 2f(r+1)\). For odd \(f>1\), transitivity requires \(r^f+1\le 2f(r+1)\), leaving **only \(r=2,f=3,q=8\)**.

- For \(f=1\), take any torus inverter \(a\in T\), \(b=1\), and \(h=\alpha^{-2}\). Then \([a,\alpha]=h\ne1\) because \(\alpha\) has composite order.
- At \(q=8\), \(k=4\) or \(7\bmod9\). Take \(a:i\mapsto i+1,\ b=1,\ h:i\mapsto i+1-k\). Then \([a,\alpha]=h\ne1\), and \(h\) commutes with \(\alpha\) because \((k-1)^2=0\bmod9\). For example, \(\alpha(i)=7i+1\) gives \(h(i)=i+3\). Its class has **168 columns but only 137 distinct row outputs**.

**Unipotent power.** Normalize \(\alpha^f=U(1)\), with \(U(c):x\mapsto x+c\). Commutation with \(U(1)\) forces \(\alpha(x)=F(x)+t\), where \(\operatorname{Tr}_{K/K_0}(t)=1\), and \(C_T(\alpha)=U(K_0)\). Thus \(\infty\) is a singleton orbit; the other \(H\)-orbits are the preimages of cycles on \(K/K_0\) under \(x\mapsto F(x)+t\). For \(m\mid f\), the number of quotient points fixed by its \(m\)-th power is \(r^{m-1}\) if \(p\nmid f/m\), and zero otherwise. Indeed the fixed-coset equation, traced to \(K^{F^m}\), requires \((f/m)c=1\) for \(c\in K_0\); when soluble it has \(r^m\) point representatives. This determines all orbit multiplicities. The character test is always silent because \(\alpha\) fixes exactly one point.

Write \(D(s):x\mapsto sx\). The following certificates cover all unipotent cases; \(f=1\) cannot occur because then \(\alpha\) has prime order.

| Condition | Certificate |
|---|---|
| \(p\mid f\) | Solve \(z-F(z)=1\), possible since \(1\) has trace zero. Take \(a=U(z),\ b=1,\ h=U(1)\). |
| \(p\nmid f,\ f\) odd | Choose \(z\notin K_0\), put \(v=z-F(z)\) and \(c=N_{K/K_0}(v)\). Take \(a=U(z),\ b=D(v/c),\ h=U(c)\). The ratio \(v/c\) is a square: in odd characteristic the norm exponent is odd, and in even characteristic every nonzero element is a square. |
| \(p\nmid f,\ f\) even | Put \(s=-1,\ v=(s-1)/f\in K_0^\times\). Solve \(z-F(z)=v-(s-1)t\), whose right side has trace zero. Take \(a=U(z)D(s),\ b=1,\ h=U(v)\). Here \(p\) is odd and \(-1\) is a square in \(K\). |

Direct composition gives \([a,\alpha]=bhb^{-1}\) in each row. The three constructions and the orbit counts were checked by exact finite-field arithmetic in **25, 34, and 11** field-generator cases, respectively. Thus every family missed by the projective-line test has a collision certificate, not merely a failed search for a latin example.
