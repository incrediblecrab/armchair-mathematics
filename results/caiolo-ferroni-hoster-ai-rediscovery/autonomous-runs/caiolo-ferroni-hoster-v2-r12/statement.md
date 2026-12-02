> **Conjecture 7.3** For every matroid \(\mathrm M\), the dual Chow polynomial of \(\mathrm L(\mathrm M)\) has only nonpositive real zeros.

- **Matroid notation (§6.1):** “Let \(\mathrm M\) be a matroid of rank \(r\) on the ground set \(E\). We write \(\mathrm L(\mathrm M)\) for its lattice of flats, and we abbreviate \(\mathrm H^*_{\mathrm M}(x):=\mathrm H^*_{\mathrm L(\mathrm M)}(x)\).”

- **Choice of kernel (§4):** “In this section we shall be concerned only with the case in which \(\kappa=\chi\) is the characteristic function of \((P,\rho)\), and all the Chow functions, dual Chow functions, and KLS functions alluded to in this section refer only to this case.”

- **Dual Chow polynomial (Definition 3.1):** “Let \(\kappa\) be a \((P,\rho)\)-kernel on a poset of rank \(r\). The dual Chow function associated to \(\kappa\), denoted by \(\mathrm H^*\), is the Chow function associated with the kernel \((\kappa^{\mathrm{rev}})^{\mathrm{sgn}}\). If \(P\) is bounded, we call
  \[
  \mathrm H^*_P(x)=\mathrm H^*_{\widehat 0\widehat 1}(x)
  \]
  the dual \(\kappa\)-Chow polynomial of \(P\).”

- **Chow function (§2.3, Definition 2.4):** “Then, one defines the object \(\overline{\kappa}\in\mathcal I_\rho(P)\) by
  \[
  \overline{\kappa}_{st}(x)=
  \begin{cases}
  \dfrac{1}{x-1}\kappa_{st}(x)&\text{if }s<t\\
  -1&\text{if }s=t.
  \end{cases}
  \]”
  “Let \(\kappa\) be a \((P,\rho)\)-kernel. The Chow function associated to \(\kappa\), or the \(\kappa\)-Chow function, is defined as the element \(\mathrm H\in\mathcal I_\rho(P)\) defined by
  \[
  \mathrm H=-(\overline{\kappa})^{-1}.
  \]”

- **Reversal (§2.2) and sign twist (§3.1):** “On this subalgebra there is a natural involution \(a\mapsto a^{\mathrm{rev}}\), defined interval-wise by
  \[
  (a^{\mathrm{rev}})_{st}(x)=x^{\rho_{st}}a_{st}(x^{-1}).
  \]”
  “For an element \(a\in\mathcal I_\rho(P)\), define its sign twist \(a^{\mathrm{sgn}}\) by
  \[
  (a^{\mathrm{sgn}})_{st}(x)=(-1)^{\rho_{st}}a_{st}(x).
  \]”

- **Kernel (Definition 2.2) and characteristic function (Definition 2.8):** “An element \(\kappa\in\mathcal I_\rho(P)\) is said to be a \((P,\rho)\)-kernel if \(\kappa_{ss}(x)=1\) for all \(s\in P\) and \(\kappa^{-1}=\kappa^{\mathrm{rev}}\).” “The characteristic function associated with \((P,\rho)\) is the element \(\chi\in\mathcal I_\rho(P)\) defined by
  \[
  \chi=\mu\cdot\zeta^{\mathrm{rev}}=\zeta^{-1}\cdot\zeta^{\mathrm{rev}}.
  \]”

- **Incidence algebra, zeta function, and Möbius function (§2.1):** “Equivalently, an element \(a\in\mathcal I(P)\) assigns to each interval \([s,t]\) a polynomial \(a_{st}(x)\in\mathbb Z[x]\).” “The multiplication in \(\mathcal I(P)\) is given by convolution:
  \[
  (ab)_{st}(x)=\sum_{s\le w\le t}a_{sw}(x)\,b_{wt}(x),\qquad\text{for every }s\le t\text{ in }P.
  \]”
  “A fundamental invertible element in \(\mathcal I(P)\) is given by the zeta function \(\zeta\in\mathcal I(P)\) that is defined by
  \[
  \zeta_{st}=1\qquad\text{for all }s\le t.
  \]
  Its inverse, known as the Möbius function, is denoted by \(\mu=\zeta^{-1}\).”

- **Weak rank and degree convention (§§2.1–2.2):** “The set of all closed intervals of \(P\) will be denoted \(\operatorname{Int}(P)\).” “A weak rank function on \(P\) is a map \(\rho:\operatorname{Int}(P)\to\mathbb Z_{\ge0}\) such that the following two conditions hold: (i) If \(s<t\), then \(\rho_{st}>0\). (ii) If \(s\le w\le t\), then \(\rho_{st}=\rho_{sw}+\rho_{wt}\).” “Given a weak rank function \(\rho\) on a locally finite poset \(P\), we consider the following subalgebra of \(\mathcal I(P)\):
  \[
  \mathcal I_\rho(P)=\{a\in\mathcal I(P):\deg a_{st}(x)\le\rho_{st}\text{ for all }s\le t\text{ in }P\}.
  \]”
