> They led us to conjecture in addition to Theorem 1.2 that the denominator degree of \(H_P\) is exactly \(|P|\).

- “A necklace \(N\) of black and white beads is an equivalence class of sequences of letters \(\{B,W\}\) under cyclic rotation. We call \(N\) a primitive necklace if it cannot be written as a concatenation \(N=P^k=PP\cdots P\) of copies of another necklace \(P\). We will reserve \(P\) for primitive necklaces.”
- “For any primitive necklace \(P\) of length \(p\), there are \(p\) elements in the recurrent set \(C_{P^k}\) for any \(k\).”
- “The operation \(\lambda\to\beta(\lambda)\) is described as: in each step, take one from each part, form a new part and put the parts in weakly decreasing order.”
- “Brandt [2] showed there is a bijection \(\mathcal{O}:\text{necklaces}\longrightarrow\text{BS orbits},\quad N\longmapsto\mathcal{O}_N\) that maps a necklace to the orbit of Bulgarian Solitaire system which has the unique recurrent cycle \(C_N\) represented by the necklace.”
- “We will also be interested in the non-recurrent elements \(\lambda\) in \(\mathcal{O}_N\), and the distribution of the following level statistic on the orbit:
  \[
  \operatorname{level}(\lambda):=\min\{m\in\{0,1,2,\ldots\}:\beta^m(\lambda)\in C_N\}.
  \]”
- “Our main results concern its generating function, which is defined as the following polynomial in \(\mathbb Z[x]\):
  \[
  D_N(x):=\sum_{\lambda\in\mathcal{O}_N}x^{\operatorname{level}(\lambda)}.
  \]”
- “Theorem 1.2. For primitive necklaces \(P\) with \(|P|\geq 3\), there is a power series \(H_P(x)\) in \(\mathbb Z[[x]]\) such that the sequence of generating functions \((D_{P^k})_{k=0}^{\infty}\) converges to \(H_P(x)\) coefficient-wise. Moreover, \(H_P(x)\) is a rational function having denominator polynomial of degree at most \(|P|\) and numerator degree at most \(2|P|\).”
