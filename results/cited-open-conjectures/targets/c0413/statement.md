> Conjecture 1.2 ([16, Conj. 6.2]). Let Q be a quandle. Then every nonzero idempotent element u ∈ Z[Q] has augmentation ε(u) = 1.

- **Magma (Definition 2.1):** “A magma is a set \(Q\) equipped with a binary operation \(\triangleleft : Q \times Q \to Q\).”
- **Magma homomorphism (Definition 2.1):** “Let \((Q,\triangleleft)\) and \((Q',\triangleleft')\) be magmas. A map \(\varphi : Q \to Q'\) is called a homomorphism of magmas if \(\varphi(x \triangleleft y) = \varphi(x) \triangleleft' \varphi(y)\) for all \(x,y \in Q\).”
- **Multiplication maps (Definition 2.1):** “Let \((Q,\triangleleft)\) be a magma, and fix \(x \in Q\). The left-multiplication and right-multiplication maps are \(L_x,R_x : Q \to Q,\quad L_x(y) := x \triangleleft y,\quad R_x(y) := y \triangleleft x\).”
- **Rack and notation (§2.1):** “A rack is a magma \((Q,\triangleleft)\) such that each right-multiplication map \(R_x\) is a magma automorphism. In particular, \(\triangleleft\) distributes over itself on the right.” “When there is no ambiguity, we will often refer to a rack \((Q,\triangleleft)\) by its underlying set \(Q\).”
- **Quandle (Definition 2.2):** “Let \((Q,\triangleleft)\) be a rack.” “We say that \(Q\) is a quandle if \(x \triangleleft x = x\) for all \(x \in Q\).”
- **Coefficient ring (§2.2):** “Henceforth, \(k\) denotes a commutative ring, usually an integral domain.”
- **Quandle ring (Definition 2.11):** “Let \(Q\) be a quandle. The quandle ring or quandle algebra \(k[Q] := (k^{(Q)},\ast)\) is the free \(k\)-module \(k^{(Q)}\) equipped with the following (nonassociative nonunital) ring multiplication:
  \[
  \left(\sum_{x\in Q}\alpha_x x\right)\ast\left(\sum_{y\in Q}\beta_y y\right)
  :=\sum_{x,y\in Q}\alpha_x\beta_y(x\triangleleft y),\qquad \alpha_x,\beta_y\in k.
  \]”
- **Augmentation (Definition 2.11):** “The augmentation map is the \(k\)-algebra homomorphism
  \[
  \varepsilon : k[Q]\to k,\qquad \sum_{x\in Q}\alpha_x x\mapsto\sum_{x\in Q}\alpha_x.
  \]”
- **Idempotent identity (proof of Proposition 2.15(i)):** “\(v = v \ast v\)”
