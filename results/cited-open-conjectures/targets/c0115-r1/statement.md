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

Added after reading the original, pending the reviewer's check: D. K. Bhunia, C. Fernández-Córdoba, C. Vela and M. Villanueva, "Equivalences among Z_{p^s}-linear Generalized Hadamard Codes", arXiv:2203.15407v1 (published as reference [6] of the citing paper), quoted from rendered pages 20–21. The sentence above combines two conjectures; the one about rank and kernel together is the one of [6, Section 3], and it is stated there for p = 3 only: "From Tables 1 and 2, we can also see that the Z_{3^s}-linear GH codes of length 3^t with t ≤ 10 having the same values (r, k) are the ones which are equivalent by Theorem 3.1. We conjecture that this is true for any t ≥ 11." Here r is the rank and k the dimension of the kernel. The other conjecture in the sentence, that the rank alone classifies the codes of a given length for a fixed s ([8, Section 7]), is not this target. The statement is therefore the original conjecture for p = 3 and every t ≥ 11, and a counterexample is a pair of Z_{3^s}-linear GH codes H^{t_1,...,t_s} of the same length 3^t, for some t ≥ 11 (s may differ between the two) that have the same rank and the same kernel dimension but are not equivalent. By the citing paper's classification (Theorem 7.2: two reduced codes of the same length are equivalent if and only if their parameters are equal), this means two reduced codes of length 3^t with different parameters and equal rank and kernel dimension. A pair for another prime p, or for t ≤ 10, does not refute the original.
