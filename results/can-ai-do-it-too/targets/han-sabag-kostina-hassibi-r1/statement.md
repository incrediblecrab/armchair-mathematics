> **Conjecture 1 (Lyapunov positivity).** Let \(J\) be the unique solution to the Lyapunov equation
> \[
> J=BJB-\Gamma^{T}(I+H\Pi H)^{-1}\Gamma+B\Gamma^{T}\Gamma B, \tag{23}
> \]
> where \(J\in\mathbb{R}^{k\times k}\) and \(\Gamma\in\mathbb{R}^{n\times k}\). \(B=\operatorname{diag}(b_1,\ldots,b_k)\), \(b_i<1\ \forall i\) and \(H=\operatorname{diag}(h_1,\ldots,h_n)\) are fixed matrices. For a feasible problem instance (given \(B,H\)), there exists an optimal solution \(\Gamma^*\) to
> \[
> \inf_{\substack{\Pi\succeq 0,\,J\succ 0,\,\Gamma:\\(23),\ \Pi\text{ is diagonal}}}\operatorname{Tr}(\Pi) \tag{24}
> \]
> that has exactly one non-zero entry per column.

- “Matrices and vectors are denoted with uppercase letters, while scalars are denoted with lowercase mathematical font.”
- “a \(k\)-dimensional Gauss-Markov source (Def. 2) for transmission over an \(n\)-input MIMO AWGN channel (Def. 1) with power constraint \(p\)”
- “Assumption 2. The source is strictly unstable, so \(A_s=0\), and \(A_u\) in (4) has distinct eigenvalues.”
- “We consider a channel with a diagonal channel matrix, \(H=\operatorname{diag}\{h_1,\ldots,h_n\}\), \(h_1\ge h_2\ge\ldots\ge h_n\), and identity noise covariance, \(Z_t\sim\mathcal N(0,I)\).”
- “\(\Pi=\operatorname{diag}(\pi_1,\ldots,\pi_n),\)” (21). “\(\sum_{i=1}^{n}\pi_i=p.\)” (20). “The power allocations must satisfy (20) where \(p\) is the total power constraint.”
- “Let \(\Gamma_i\) denote the \(i\)th row of \(\Gamma\).” “Each set, \(\mathcal S_i\), of the partition \(\{\mathcal S_i\}_{i=1}^{n}\) contains the indices of unstable modes assigned to channel \(i\).”
