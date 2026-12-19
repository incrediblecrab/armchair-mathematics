> General formulas would decide the conjectures of [8, Section 7] and [6, Section 3]. They state that the rank classifies the codes \(H^{t_1,\ldots,t_s}\) of a given length for a fixed \(s\), and that the rank and the dimension of the kernel classify all the codes of a given length.

- **Rank:** “The rank of a code \(C\) over \(\mathbb Z_p\), denoted by \(\operatorname{rank}(C)\), is the dimension of its linear span \(\langle C\rangle\).”
- **Kernel and its dimension:** “Following [3, 27], the kernel of \(C\) is
  \[
  K(C)=\{x\in\mathbb Z_p^N:x+C=C\},
  \]
  and its dimension is denoted by \(\operatorname{ker}(C)\).”
- **Equivalence:** “Two codes \(C_1\) and \(C_2\) over \(\mathbb Z_p\) of length \(N\) are said to be equivalent if there are a vector \(y\in\mathbb Z_p^N\) and a monomial map \(\mu\) such that
  \[
  C_2=\{y+\mu(x):x\in C_1\}.
  \]”
- **Monomial map:** “Let \(S_N\) be the symmetric group of permutations on \(\{1,\ldots,N\}\), and let \(\mathbb Z_p^*=\mathbb Z_p\setminus\{0\}\). For \(\pi\in S_N\) and \(a=(a_1,\ldots,a_N)\in(\mathbb Z_p^*)^N\), we define the monomial map \(\mu_{\pi,a}\) of \(\mathbb Z_p^N\) by \(\mu_{\pi,a}(x)_{\pi(i)}=a_ix_i\) for \(1\le i\le N\).”
- **Code family, length, and parameters:** “A recursive construction of \(\mathbb Z_{p^s}\)-additive GH codes is given in [17] for \(p=2\) and in [8] for any prime \(p\). For nonnegative integers \(t_1,\ldots,t_s\) with \(t_1\ge1\), it provides a \(\mathbb Z_{p^s}\)-additive GH code \(\mathcal H_p^{t_1,\ldots,t_s}\) of type \((n;t_1,\ldots,t_s)\). Its image \(H_p^{t_1,\ldots,t_s}=\Phi_s(\mathcal H_p^{t_1,\ldots,t_s})\) is a \(\mathbb Z_{p^s}\)-linear GH code of length \(p^t\), where
  \[
  t+1=\sum_{i=1}^{s}(s-i+1)t_i, \tag{1}
  \]
  and we call \((t_1,\ldots,t_s)\) the parameters of this code.”
- **Scope of “all the codes”:** “As in [8, 6], by the \(\mathbb Z_{p^s}\)-linear GH codes of length \(p^t\) we mean the codes \(H_p^{t_1,\ldots,t_s}\) of that length, with \(s\ge1\).”
- **Fixed prime and notation:** “From now on, \(p\) is a fixed prime. We write \(\mathcal H^{t_1,\ldots,t_s}\) and \(H^{t_1,\ldots,t_s}\) instead of \(\mathcal H_p^{t_1,\ldots,t_s}\) and \(H_p^{t_1,\ldots,t_s}\) when no confusion can arise.”

Added by a person after reading the original: D. K. Bhunia, C. Fernández-Córdoba, C. Vela and M. Villanueva, "On the equivalence of Z_{p^s}-linear generalized Hadamard codes", Designs, Codes and Cryptography 92 (2024) 999–1022, doi:10.1007/s10623-023-01325-2. This is the published version, which the citing paper cites as [6]; it is quoted from rendered page 20 of the open-access PDF. The sentence above combines two conjectures; the one about rank and kernel together is the one of [6, Section 3]: "From Tables 3 and 4, we can also see that the Z_{3^s}-linear GH codes of length 3^t with t ≤ 10 having the same values (r, k) are the ones which are equivalent by Theorem 7. The same happens for Z_{5^s}-linear GH codes of length 5^t with t ≤ 8 by Table 5, and the same was known for Z_{2^s}-linear GH codes of length 2^t with t ≤ 11 [12]. We conjecture that this is true in general, for any t ≥ 3 and p prime." Here r is the rank and k the dimension of the kernel. The arXiv preprint (arXiv:2203.15407v1, rendered page 21) stated this conjecture for p = 3 and t ≥ 11 only. The published version, which is the one cited, states it for every prime p and every t ≥ 3, so the scope of the extracted statement (any prime) is the original's. The other conjecture in the sentence, that the rank alone classifies the codes of a given length for a fixed s ([8, Section 7]), is not this target. By the citing paper's Corollary 7.8 (rendered page 20), for t ≥ 3 the linear code H^{t+1} and the nonlinear reduced codes of length p^t form a complete system of representatives for the equivalence classes of the Z_{p^s}-linear GH codes of length p^t with s ≥ 1. Reduced means s ≥ 2 and t_1 ≥ 2 (its Definition 3.1, rendered page 7). A code containing 0 has kernel dimension equal to its rank exactly when it is linear. A counterexample is therefore two different nonlinear reduced codes H^{t_1,...,t_s} and H^{t'_1,...,t'_{s'}} (s and s' may differ) of the same length p^t, with t ≥ 3, that have the same rank and the same kernel dimension. [6] reports no such pair for p = 2 with t ≤ 11, p = 3 with t ≤ 10 or p = 5 with t ≤ 8, and reports no check for p ≥ 7.
