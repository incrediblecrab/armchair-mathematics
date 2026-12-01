> **Conjecture 1 (Lyapunov positivity).** Let \(J\) be the unique solution to the Lyapunov equation
> \[
> J=BJB-\Gamma^{T}(I+H\Pi H)^{-1}\Gamma+B\Gamma^{T}\Gamma B, \tag{23}
> \]
> where \(J\in\mathbb{R}^{k\times k}\) and \(\Gamma\in\mathbb{R}^{n\times k}\). \(B=\operatorname{diag}(b_1,\ldots,b_k)\), \(b_i<1\ \forall i\) and \(H=\operatorname{diag}(h_1,\ldots,h_n)\) are fixed matrices. For a feasible problem instance (given \(B,H\)), there exists an optimal solution \(\Gamma^*\) to
> \[
> \inf_{\substack{\Pi\succeq 0,\,J\succ 0,\,\Gamma:\\(23),\ \Pi\text{ is diagonal}}}\operatorname{Tr}(\Pi) \tag{24}
> \]
> that has exactly one non-zero entry per column.

- **Notation:** “Matrices and vectors are denoted with uppercase letters, while scalars are denoted with lowercase mathematical font.”
- **Dimensions:** “a \(k\)-dimensional Gauss-Markov source (Def. 2) for transmission over an \(n\)-input MIMO AWGN channel (Def. 1)”
- **Source convention:** “Assumption 2. The source is strictly unstable, so \(A_s=0\), and \(A_u\) in (4) has distinct eigenvalues.” “We limit the source to being strictly unstable so that there are no eigenvalues on the unit circle and a Lyapunov equation of the form \(X=AXA^{T}+W\) has a unique solution [34, Lem. D.1.1].”
- **Channel convention:** “We consider a channel with a diagonal channel matrix, \(H=\operatorname{diag}\{h_1,\ldots,h_n\}\), \(h_1\geq h_2\geq\ldots\geq h_n\), and identity noise covariance, \(Z_t\sim N(0,I)\).”
- **Power allocation:** “\(\Pi=\operatorname{diag}(\pi_1,\ldots,\pi_n),\)” (21). “The power allocations must satisfy (20) where \(p\) is the total power constraint.”
- **Encoder notation:** “Let \(\Pi^{1/2}H^{T}H\Pi^{1/2}=U\Lambda U^*\) (54) be a singular value decomposition, where \(U\) is unitary and \(\Lambda\) is diagonal with decreasing positive entries.” “We define the notation \(\Gamma\triangleq U\Pi^{-\frac12}\widetilde{\Gamma}.\)” (55).
