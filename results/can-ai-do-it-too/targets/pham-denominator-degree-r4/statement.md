> They led us to conjecture in addition to Theorem 1.2 that the denominator degree of \(H_P\) is exactly \(|P|\).

- “The operation \(\lambda\to\beta(\lambda)\) is described as: in each step, take one from each part, form a new part and put the parts in weakly decreasing order.”
- “A necklace \(N\) of black and white beads is an equivalence class of sequences of letters \(\{B,W\}\) under cyclic rotation. We call \(N\) a primitive necklace if it cannot be written as a concatenation \(N=P^k=PP\cdots P\) of copies of another necklace \(P\). We will reserve \(P\) for primitive necklaces. We also say a binary sequence encodes a necklace class \(N\) if the sequence represents an element of the class \(N\) when we assign \(1\) for \(B\) and \(0\) for \(W\).”
- “Brandt [2] showed there is a bijection
  \[
  \begin{aligned}
  O:\text{necklaces}&\longrightarrow\text{BS orbits}\\
  N&\longmapsto O_N
  \end{aligned}
  \]
  that maps a necklace to the orbit of Bulgarian Solitaire system which has the unique recurrent cycle \(C_N\) represented by the necklace. Specifically, if the necklace \(N\) is of length \(m\), a partition \(\lambda\) is in the corresponding recurrent cycle \(C_N\) if its difference labelling from the staircase \(\Delta_{m-1}=(m-1,\ldots,1,0)\), defined as
  \[
  \lambda^-=\lambda-\Delta_{m-1},
  \]
  encodes the necklace class \(N\).”
- “We will also be interested in the non-recurrent elements \(\lambda\) in \(O_N\), and the distribution of the following level statistic on the orbit:
  \[
  \operatorname{level}(\lambda):=\min\{m\in\{0,1,2,\ldots\}:\beta^m(\lambda)\in C_N\}.
  \]
  Our main results concern its generating function, which is defined as the following polynomial in \(\mathbb Z[x]\):
  \[
  D_N(x):=\sum_{\lambda\in O_N}x^{\operatorname{level}(\lambda)}.
  \]”
- “Theorem 1.2. For primitive necklaces \(P\) with \(|P|\geq 3\), there is a power series \(H_P(x)\) in \(\mathbb Z[[x]]\) such that the sequence of generating functions \((D_{P^k})_{k=0}^{\infty}\) converges to \(H_P(x)\) coefficient-wise. Moreover, \(H_P(x)\) is a rational function having denominator polynomial of degree at most \(|P|\) and numerator degree at most \(2|P|\).”
