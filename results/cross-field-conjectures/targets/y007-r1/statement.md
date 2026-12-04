“**Uniqueness.** The remaining part of the BGW conjecture is to prove that \(P_m\) has exactly three distinct roots in \((0,1)\) for every \(m\geq 3\).”

1. “for odd \(d\geq 5\) smoothness at the light cone \(y=1\) imposes the compatibility condition
   \[
   c(1-c^2)P_m(c^2)=0,
   \]
   where \(c=u(1)\) and \(P_m\) is a recursively constructed polynomial of degree \(m=(d-5)/2\).”

2. “Introducing
   \[
   x=\frac{1}{y},\qquad v(x)=u(1/x),
   \]
   we rewrite equation (1.2) as
   \[
   (x^2-1)v''-2mxv'+(2m+3)v(1-v^2)=0. \tag{2.1}
   \]
   Inserting the formal expansion,
   \[
   v(x;c)=\sum_{n\geq 0}a_n(c)(x-1)^n,\qquad a_0(c)=c, \tag{2.2}
   \]
   into (2.1) and setting the coefficient of each power of \((x-1)\) to zero gives the recurrence relation
   \[
   2(n+1)(n-m)a_{n+1}+[n^2-(2m+1)n+(2m+3)]a_n
   -(2m+3)\sum_{\substack{i,j,k\geq 0\\i+j+k=n}}a_i a_j a_k=0. \tag{2.3}
   \]”

3. “This recurrence determines the coefficients \(a_1(c),\ldots,a_m(c)\) successively from \(a_0=c\). At \(n=m\) the coefficient of \(a_{m+1}\) vanishes, leaving the compatibility condition \(K_m(c)=0\), where
   \[
   K_m(c)=[-m(m+1)+(2m+3)]a_m(c)
   -(2m+3)\sum_{i+j+k=m}a_i(c)a_j(c)a_k(c). \tag{2.4}
   \]”

4. “We define the resonance polynomial \(P_m\) by
   \[
   K_m(c)=(-1)^m c(1-c^2)P_m(c^2). \tag{2.5}
   \]
   The factor \((-1)^m\) is included for later convenience. The polynomial \(P_m\) agrees, up to a nonzero constant factor, with the resonance polynomial of [1].”

5. “The explicit solutions (1.3) yield the two roots \(z_\pm=u_\pm(1)^2\), given by
   \[
   z_\pm=\frac{d^3-16d^2+89d-146\ \pm\ 4(d-7)\sqrt{3(d-2)(d-4)}}{(d-2)(d-1)^2}. \tag{3.1}
   \]”

6. “In their recent paper, Bizoń, Glogić, and Wasserman [1] used a shooting argument to prove that for \(m\geq 3\) each root of \(P_m\) in \((0,1)\) determines a unique (modulo reflection) smooth self-similar profile. Their result reduces the classification of these profiles in odd spatial dimensions \(d\geq 11\) to the algebraic problem of counting roots of \(P_m\) in \((0,1)\).”
