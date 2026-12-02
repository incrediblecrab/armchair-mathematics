> Atashpendar et al. [1] subsequently studied the posterior distribution by clustering supersequences and using run lengths, and describe the conjecture that constant words minimize the entropy and alternating words maximize it.

- “Throughout the paper, \(n\) is the received length. Thus the transmitted length is \(n+k\) for \(k\) deletions and \(n-k\) for \(k\) insertions. In [7], \(n\) instead denotes transmitted length. All logarithms below have base two.”
- “For finite binary words \(u\) and \(v\), let \(e(u,v)\) be the number of increasing index sets of \(v\) whose selected symbols form \(u\). Set \(e(\varnothing,v)=1\). Let \(A_n=0101\cdots\) be the alternating word of length \(n\), and write \(\bar y\) for bitwise complementation.”
- “For insertion we assume \(n\ge k\). The channel chooses an error-position set uniformly, and insertion symbols are independent uniform bits. Uniform transmission means that every input word of the prescribed length has the same prior probability.”
- “Define
  \[
  f(t)=t\log t\quad(t>0),\qquad f(0)=0,
  \]
  and
  \[
  \Phi_{D,k}(y)=\sum_{x\in\{0,1\}^{n+k}}f(e(y,x)),\qquad Z_{D,k}=2^k\binom{n+k}{k},\tag{1}
  \]
  \[
  \Phi_{I,k}(y)=\sum_{x\in\{0,1\}^{n-k}}f(e(x,y)),\qquad Z_{I,k}=\binom nk.\tag{2}
  \]”
- “The posterior probabilities of input words, given \(y\), are \(e(y,x)/Z_{D,k}\) and \(e(x,y)/Z_{I,k}\), respectively. Consequently
  \[
  H_{D,k}(y)=\log Z_{D,k}-\frac{\Phi_{D,k}(y)}{Z_{D,k}},\qquad
  H_{I,k}(y)=\log Z_{I,k}-\frac{\Phi_{I,k}(y)}{Z_{I,k}}.\tag{3}
  \]”
