```python
# Atar and Levit, arXiv:2611.03960v1, p. 11:
#
# Remark 3.4. The largest matrix which plays a role in the proof of Theorem 3.2 has size
# 4 × 4. Hence the proof applies in the same way for actions of the finite group GLn (Fq ) on
# the set C n provided n ≥ 4. We have not made any attempt to optimize the bound n ≥ 4,
# and it may work for actions of GL3 (Fq ) or GL2 (Fq ) too.
#
# Theorem 3.2. Let C be a set with |C| = q r where r ∈ N. Let red ∈ C be a distinguished
# color. Suppose GL∞ (Fq ) admits a local permutational action on the product set C N . Assume
# that the action satisfies the properties
#      (1) the constant vector ρ = (red)n∈N ∈ C N is a fixed point for the action, and
#      (2) if A ∈ GLn (Fq ) is a matrix not admitting 1 as an eigenvalue then the only fixed
#          point of the induced action of A on C n is the tuple ρn = (red)ni=1 .
# There exist k, ℓ ∈ N0 with k + ℓ = r and a bijection π : C → Fkq × Fℓq such that the bijection
# π N : C N → V k,ℓ is GL∞ (Fq )-equivariant. The bijection π satisfies π(red) = (0, 0) ∈ Fkq × Fℓq .
#
# Section 1.7:
# We let N0 = N ∪ {0} denote the set of non-negative integers.
# Let Fq denote the finite field of order q.
#
# Section 2.1:
# Let f be a finitary basis and I ⊂ N an index set. We define SLI (f ) to be the subgroup
# of all matrices g ∈ SL∞ (Fq ) keeping invariant the subspace spanFq { f i : i ∈ I } and fixing
# pointwise the complementary subspace spanFq { f i : i ∈ N \ I }. An element of SLI (f ) is
# said to be supported on the index set I in basis f .
#
# If the index set I ⊂ N is finite with
# |I| = n then we obtain a natural embedding
#                                  SLn (Fq ) → SLI (f ) ⊆ SL∞ (Fq )
# which is an isomorphism onto its image. The image of a matrix A ∈ SLn (Fq ) under this
# embedding with respect to the standard basis e will be denoted by [A]I .
#
# All the notations and remarks in the previous paragraph apply mutatis mutandis to the
# general linear group GL∞ (Fq ).
#
# Section 2.2:
# We let V and Vb denote the vector space ∏n∈N Fq
# equipped respectively with the standard and the dual actions of the finitary group GL∞ (Fq ).
# The standard action is given by A · v = Av and the dual action is given by A · φ = (A−1 )t φ
# for all A ∈ GL∞ (Fq ), v ∈ V and φ ∈ Vb .
#
# For each fixed k, ℓ ∈ N0 we let V k,ℓ denote the product space V k × Vb ℓ with the suitable
# product GL∞ (Fq )-action.
#
# Section 3:
# Fix a prime power q.
# Given an arbitrary set C, a point γ ∈ C N in the
# product set and an index set I = {i1 < · · · < in §} ⊂ N we denote γI = (γik )nk=1 ∈ C n .
#
# Definition 3.1. Let C be a finite set. Consider an arbitrary action of the group GL∞ (Fq )
# on the product set C N . The action is called local if for every n ∈ N, finite subset I ⊂ N with
# |I| = n and matrix A ∈ GLn (Fq ) we have
#                            γI = δI ⇒ ([A]I γ)I = ([A]I δ)I   ∀γ, δ ∈ C N
# and
#                                 ([A]I γ)N\I = γN\I ∀γ ∈ C N .
# The action is called permutational if permutation matrices act in the standard manner.
# Namely, if Pσ ∈ GL∞ (Fq ) is a permutation matrix corresponding to the finitary permutation
# σ ∈ S∞ then
#                                        (Pσ · γ)i = γσ(i)
# for every γ ∈ C N .
#
# A local action as in Definition 3.1 induces for every n ∈ N an action of the group
# GLn (Fq ) on the product set C n of n-tuples of colors, by means of identifying this group
# with the subgroup GLn (Fq ) = GL{1,...,n} (Fq ) ≤ GL∞ (Fq ).
#
# Convention immediately preceding Remark 3.4:
# We will be making the following identification implicitly: for any pair n, m ∈ N∪{∞} where
# n ≤ m we identify the product set C n with the subset { γ ∈ C m : γi = red for all i > n } of
# the larger product set C m . Since the action of GL∞ (Fq ) is local, this subset is invariant
# under the action of the subgroup GLn (Fq ), and this action coincides with the restriction of
# the action of GLm (Fq ) on C m .

import json
from itertools import permutations, product


PAPER_STATEMENT = """Remark 3.4. The largest matrix which plays a role in the proof of Theorem 3.2 has size
4 × 4. Hence the proof applies in the same way for actions of the finite group GLn (Fq ) on
the set C n provided n ≥ 4. We have not made any attempt to optimize the bound n ≥ 4,
and it may work for actions of GL3 (Fq ) or GL2 (Fq ) too."""

WITNESS = r'''{"n": 2, "q": 2, "r": 2, "zero": 0, "colors": "Integers from 0 through 2^r-1, viewed as binary vectors.", "transposition": [[1, 1], [2, 2]], "action": "Let T swap the indicated ordered pairs and fix all others; for g with rows (a,b),(c,d), apply T, then (x,y)->((a*x) XOR (b*y),(c*x) XOR (d*y)), then T."}'''


def linear(g, point):
    a, b, c, d = g
    x, y = point
    return (a * x) ^ (b * y), (c * x) ^ (d * y)


def multiply(g, h):
    a, b, c, d = h
    u, w = linear(g, (a, c))
    v, z = linear(g, (b, d))
    return u, v, w, z


def equivariant(action, pi, k):
    for g, images in action.items():
        a, b, c, d = g
        dual = (d, c, b, a)  # Inverse transpose: det(g) = 1 and -1 = 1 in F_2.
        for (x, y), (u, v) in images.items():
            for j, column in enumerate(zip(pi[x], pi[y])):
                model = g if j < k else dual
                if linear(model, column) != (pi[u][j], pi[v][j]):
                    return False
    return True


def decide(witness):
    n, q, r, red = (witness[key] for key in ("n", "q", "r", "zero"))
    if (n, q) != (2, 2):
        raise ValueError("The supplied XOR action specifies binary 2-by-2 matrices.")
    if r < 1:
        return False, "The color exponent is not a positive integer."

    colors = tuple(range(1 << r))
    if len(colors) != q**r or red not in colors:
        return False, "The color set or distinguished color fails the hypotheses."
    points = tuple(product(colors, repeat=n))
    u, v = map(tuple, witness["transposition"])
    if u == v or u not in points or v not in points:
        return False, "The specified transposition is not a transposition of color tuples."

    swap = {u: v, v: u}

    def T(p):
        return swap.get(p, p)

    group = tuple(
        g for g in product(range(q), repeat=4)
        if (g[0] * g[3] - g[1] * g[2]) % q != 0
    )
    action = {g: {p: T(linear(g, T(p))) for p in points} for g in group}
    identity = (1, 0, 0, 1)

    if any(action[identity][p] != p for p in points) or any(
        action[multiply(g, h)][p] != action[g][action[h][p]]
        for g in group for h in group for p in points
    ):
        return False, "The reconstructed maps fail the group action laws."
    if any(action[(0, 1, 1, 0)][p] != p[::-1] for p in points):
        return False, "The nonidentity permutation matrix does not swap coordinates."
    if any(images[(red, red)] != (red, red) for images in action.values()):
        return False, "The constant red tuple is not fixed by the whole group."

    # GL_1(F_2) consists of [1], embedded as the identity on either singleton.
    blocks = [((0,), identity), ((1,), identity)] + [((0, 1), g) for g in group]
    field_vectors = tuple(product(range(q), repeat=n))
    for indices, g in blocks:
        outside = tuple(i for i in range(n) if i not in indices)
        induced = {}
        for p, image in action[g].items():
            key = tuple(p[i] for i in indices)
            value = tuple(image[i] for i in indices)
            if any(image[i] != p[i] for i in outside):
                return False, "A supported matrix changes a color outside its block."
            if induced.setdefault(key, value) != value:
                return False, "The output on a block depends on colors outside it."

        # Test eigenvalue 1 on the block itself, not on its identity padding.
        has_one = any(
            any(x) and all(x[i] == 0 for i in outside) and linear(g, x) == x
            for x in field_vectors
        )
        if not has_one:
            fixed = {p for p, image in induced.items() if image == p}
            if fixed != {(red,) * len(indices)}:
                return False, "A block without eigenvalue 1 fails the unique-red-fixed-point condition."

    # pi is an arbitrary color bijection, not necessarily linear. Its SAME
    # value table must intertwine the actions in both positions of each pair.
    labels = tuple(product(range(q), repeat=r))
    tried = 0
    for k in range(r + 1):
        for pi in permutations(labels):
            if pi[red] != (0,) * r:
                continue
            tried += 1
            if equivariant(action, pi, k):
                return False, f"The conclusion holds for k={k}, ℓ={r-k}, with π={pi} in color order."

    return True, (
        f"All rank-two hypotheses hold, but none of the {tried} choices of split and "
        "red-preserving color bijection gives an equivariant product map. "
        "This rules out the suggested n = 2 extension without deciding n = 3 "
        "or contradicting the proved cases."
    )


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT, "reason": reason}))
```
