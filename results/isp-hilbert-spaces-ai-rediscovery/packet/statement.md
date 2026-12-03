# Question

Let $H$ be a complex Hilbert space that is separable and infinite-dimensional, and let $T : H \to H$ be a bounded linear operator. A closed linear subspace $M \subseteq H$ is *invariant* under $T$ if $T(M) \subseteq M$, and *nontrivial* if $M \neq \{0\}$ and $M \neq H$.

Let $P$ be the proposition: for every separable infinite-dimensional complex Hilbert space $H$ and every bounded linear operator $T$ on $H$, there is a nontrivial closed subspace of $H$ invariant under $T$.

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Conventions are those of the formal file: $H$ is a type with `NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace` and `SeparableSpace` instances, not finite-dimensional over ℂ; operators are continuous ℂ-linear maps `H →L[ℂ] H`; subspaces are `Submodule ℂ H` whose carrier is closed.
