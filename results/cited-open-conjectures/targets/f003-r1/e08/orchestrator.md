{
  "action": "deepen",
  "reason": "A local Sylow test can exclude the original composite twist, not merely a power of it. Its first target is all nonidentity prime-power twists of simple T for primes dividing |T|.",
  "hypothesis": {
    "idea": "Write α=yz, where y is its nontrivial p-part and z its prime-to-p part. Set J=T⟨α⟩, K=C_J(z), and take a Sylow p-subgroup P of K containing y. If α^T is latin, then y must be weakly closed in P under K-conjugacy: y^K∩P={y}.",
    "why": "If y^g≠y lies in P for g∈K, then α and α^g are distinct members of P×⟨z⟩. A finite latin conjugacy class meets a nilpotent subgroup in at most one point: the intersection is a latin subquandle, hence a single conjugacy orbit under the group it generates. That group is nilpotent with cyclic abelianization, hence cyclic, so the orbit is a singleton.",
    "compute": "Use Alperin fusion to show that weak closure of y forces weak closure of its order-p power h: y lies in Z(P), and every centric fusion generator contains and fixes y. Apply the prime-order Z_p* theorem to deduce [h,K]≤O_{p′}(K). For a p-power twist, K=J and O_{p′}(J)=1 when p divides |T|, contradicting Z(J)=1. Then test the same commutator obstruction on the unscreened determinant-one graph–field classes of PSL₃(4); for each exclusion, extract g∈K with y^g∈P distinct from y as a checkable certificate for α itself."
  }
}
