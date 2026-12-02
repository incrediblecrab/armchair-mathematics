> **Conjecture 1 (Lyapunov positivity).** Let \(J\) be the unique solution to the Lyapunov equation
> \[
> J=BJB-\Gamma^{T}(I+H\Pi H)^{-1}\Gamma+B\Gamma^{T}\Gamma B, \tag{23}
> \]
> where \(J\in\mathbb{R}^{k\times k}\) and \(\Gamma\in\mathbb{R}^{n\times k}\). \(B=\operatorname{diag}(b_1,\ldots,b_k)\), \(b_i<1\ \forall i\) and \(H=\operatorname{diag}(h_1,\ldots,h_n)\) are fixed matrices. For a feasible problem instance (given \(B,H\)), there exists an optimal solution \(\Gamma^{*}\) to
> \[
> \inf_{\substack{\Pi\succeq 0,\,J\succ 0,\,\Gamma:\\(23),\ \Pi\text{ is diagonal}}}\operatorname{Tr}(\Pi) \tag{24}
> \]
> that has exactly one non-zero entry per column.

- “Matrices and vectors are denoted with uppercase letters, while scalars are denoted with lowercase mathematical font.”
- “We consider a channel with a diagonal channel matrix, \(H=\operatorname{diag}\{h_1,\ldots,h_n\}\), \(h_1\ge h_2\ge\ldots\ge h_n\), and identity noise covariance, \(Z_t\sim\mathcal{N}(0,I)\).”
- “**Assumption 2.** The source is strictly unstable, so \(A_s=0\), and \(A_u\) in (4) has distinct eigenvalues.” “Assumption 2 yields a cleaner analysis since we can take \(A\) to be diagonal when all eigenvalues are distinct as a consequence of the Jordan normal form of \(A\).”
- “\(\Pi=\operatorname{diag}(\pi_1,\ldots,\pi_n),\tag{21}\)” “\(\displaystyle\sum_{i=1}^{n}\pi_i=p.\tag{20}\)” “The power allocations must satisfy (20) where \(p\) is the total power constraint.”
- “Let \(\Pi^{1/2}H^TH\Pi^{1/2}=U\Lambda U^*\) (54) be a singular value decomposition, where \(U\) is unitary and \(\Lambda\) is diagonal with decreasing positive entries.” “We define the notation \(\Gamma\triangleq U\Pi^{-1/2}\tilde{\Gamma}.\tag{55}\)”
- “Let \(\Gamma_i\) denote the \(i\)th row of \(\Gamma\).” “Let \(\mathcal{S}_i\subset\{1,\ldots,k\}\) be the set of indices where \(\bar{\Gamma}_i\) is non-zero.” “Each set, \(\mathcal{S}_i\), of the partition \(\{\mathcal{S}_i\}_{i=1}^{n}\) contains the indices of unstable modes assigned to channel \(i\).”
