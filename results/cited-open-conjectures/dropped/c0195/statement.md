> **Conjecture 1.** For every \(q \geq 2\) and \(n \geq 3\) there exists a maximum non-overlapping code \(C = \bigcup_{i<n}(L_iR_{n-i}) \in M_{q,n}\) that satisfies \(R_i = \emptyset\) for every \(i > \frac{n}{q+1} + 1\).

- “Throughout this paper, we let \(\Sigma\) be a finite alphabet with \(q \geq 2\) elements and \(n\) a positive integer.”
- “**Definition 1.** Words \(c_1 = x_1 \cdots x_n \in \Sigma^n\) and \(c_2 = y_1 \cdots y_n \in \Sigma^n\) are non-overlapping if
  \[
  \begin{aligned}
  \forall k \in \{1,\ldots,n-1\}:{} & x_{n+1-k}\cdots x_n \neq y_1\cdots y_k\\
  \text{and } & y_{n+1-k}\cdots y_n \neq x_1\cdots x_k.
  \end{aligned}
  \]
  In other words, no prefix of \(c_1\) occurs as a suffix of \(c_2\) and vice versa.”
- “**Definition 2.** \(X \subseteq \Sigma^n\) is a non-overlapping code if all (not necessarily distinct) elements \(c_1, c_2 \in X\) are non-overlapping.”
- “**Definition 4.** A non-overlapping code \(X\) is maximum if for all non-overlapping codes \(Y \subseteq \Sigma^n\): \(|X| \geq |Y|\).”
- “**Definition 7.** Let \(L\) and \(R\) be sets of strings.  
  (i) \((LR)\) denotes the concatenation of sets \(L\) and \(R\), i.e. the set of all strings of the form \(lr\), where \(l \in L\) and \(r \in R\),”
- “**Construction 6.** Let \(n \geq 3\). We define \(M_{q,n}\) to be the set of all codes \(C = \bigcup_{i=1}^{n-1}(L_iR_{n-i}) \subseteq \Sigma^n\), where  
  (i) \((L_1,R_1)\) is a partition of \(\Sigma\) into two non-empty parts, and  
  (ii) \((L_i,R_i)\) is a partition of \(\bigcup_{j=1}^{i-1}(L_jR_{i-j})\) for every \(i \in \{2,\ldots,n-1\}\).”
