> **Conjecture 1 (Lyapunov positivity).** Let \(J\) be the unique solution to the Lyapunov equation
> \[
> J=BJB-\Gamma^{T}(I+H\Pi H)^{-1}\Gamma+B\Gamma^{T}\Gamma B, \tag{23}
> \]
> where \(J\in\mathbb{R}^{k\times k}\) and \(\Gamma\in\mathbb{R}^{n\times k}\). \(B=\operatorname{diag}(b_1,\ldots,b_k)\), \(b_i<1\ \forall i\) and \(H=\operatorname{diag}(h_1,\ldots,h_n)\) are fixed matrices. For a feasible problem instance (given \(B,H\)), there exists an optimal solution \(\Gamma^{*}\) to
> \[
> \inf_{\substack{\Pi\succeq0,\,J\succ0,\,\Gamma:\\(23),\ \Pi\text{ is diagonal}}}\operatorname{Tr}(\Pi) \tag{24}
> \]
> that has exactly one non-zero entry per column.

- “Matrices and vectors are denoted with uppercase letters, while scalars are denoted with lowercase mathematical font.”
- “a \(k\)-dimensional Gauss-Markov source (Def. 2) for transmission over an \(n\)-input MIMO AWGN channel (Def. 1)”
- “We consider a channel with a diagonal channel matrix, \(H=\operatorname{diag}\{h_1,\ldots,h_n\}\), \(h_1\geq h_2\geq\ldots\geq h_n\), and identity noise covariance, \(Z_t\sim N(0,I)\).”
- “\(\Pi=\operatorname{diag}(\pi_1,\ldots,\pi_n),\)” (21); “\(\operatorname{Tr}(\Pi)=\sum_i\pi_i\leq p\)”
- “Let \(\Gamma_i\) denote the \(i\)th row of \(\Gamma\).” “Let \(\mathcal S_i\subset\{1,\ldots,k\}\) be the set of indices where \(\bar\Gamma_i\) is non-zero.” (66) “Each set, \(\mathcal S_i\), of the partition \(\{\mathcal S_i\}_{i=1}^{n}\) contains the indices of unstable modes assigned to channel \(i\).”
