```python
# Howladar and Ruffoni, arXiv:2611.29073v1, §3.3, immediately after the proof
# of Proposition 3.4 (quotations from the supplied text, with line wraps joined):
#
# It is worth noting that while RACGs have lots of finite-index torsion-free
# subgroups, we will show in Theorem C below that property (∗)m does not pass to
# finite-index subgroups, so it is not clear if Proposition 3.4 extends to other
# finite-index torsion-free subgroups of WL .
#
# Proposition 3.4. Let L be a flag complex. If every full subcomplex of L has property
# (∗)m , then the commutator subgroup WL′ of the RACG WL has property (∗)m .
#
# §3.1: “Let L be a simplicial complex with finitely many vertices {v1 , . . . , vn }.
# Let S(L) be the poset of simplices of L ordered by inclusion. We agree that the
# empty simplex is a simplex of L.”
# “(Note that in the literature sometimes a simplicial complex is defined as the
# collection of its simplices, but here we prefer to think of it as its geometric
# realization.)”
# §3.3: “For a collection of vertices V ⊆ L(0) , we denote by LV the full subcomplex
# of L on the vertices of V .”
#
# §3.2: “Given a finite simplicial complex L, and finite collection of groups
# G = {G1 , . . . , Gn }, corresponding to vertices of L, the graph product is the
# group defined by the following presentation
# GL = G1 ∗ ⋯ ∗ Gn /⟨[gi , gj ], gi ∈ Gi , gj ∈ Gj ∀{i, j} ∈ E(L)⟩.
# Here [a, b] = aba−1 b−1 denotes the commutators of a, b and E(L) denotes the edge
# set of L.”
# “Similarly, if Gi = Z/2Z, ∀i, then GL ≅ WL is the RACG associated to L.”
# §3.3: “The commutator subgroup WL′ of a RACG WL is the kernel of the natural map
# to the abelianization WL → (Z/2Z)n , where n = ∣L(0) ∣ is the number of vertices
# of L, and WL′ is known to be torsion-free.”
#
# §2.1: “Given a finitely generated abelian group G and n ≥ 1, a CW complex X
# having trivial reduced homology H̃i (X) = 0 for i ≠ n and Hn (X) = G is
# called a Moore space and is denoted as M (G, n).”
# §1.1: “For a topological space X, the suspension of X is the space
# ΣX = X × [−1, 1]/((x, 1) ∼ (y, 1) and (x, −1) ∼ (y, −1), ∀x, y ∈ X)”
# “If X is a compact CW complex, then we say that X has property (∗)m if the
# following holds:
# (∗)m ∶    ∃n ∈ N such that Σn X is homotopy equivalent to a wedge of Moore spaces.”
# “Let Γ be a group of finite type (i.e., admitting a finite classifying space BΓ).
# Then we say that Γ has property (∗)m if BΓ has property (∗)m .”
#
# §1.1: “The previous discussion can be synthesized by saying that all compact CW
# complexes of dimension at most 3 have property (∗)m .”
# “Lemma 2.3. A wedge of Moore spaces has trivial Steenrod squares Sqi for i ≥ 2.”

import json
from itertools import combinations, product

STATEMENT = (
    "It is worth noting that while RACGs have lots of finite-index torsion-free "
    "subgroups, we will show in Theorem C below that property (∗)m does not pass to "
    "finite-index subgroups, so it is not clear if Proposition 3.4 extends to other "
    "finite-index torsion-free subgroups of WL ."
)

WITNESS = r'''{
  "d": 4,
  "flag_complex": {"vertices": [0,1,2,3,4,5,6,7],
                   "missing_edges": [[0,1],[2,3],[4,5],[6,7]]},
  "W_action": "Vertex 2*i+b reflects x_i to 2*b-x_i and fixes the other coordinates.",
  "H_generators": [[2,[2,0,0,0]],[0,[0,2,0,0]],[8,[0,0,2,0]],[0,[0,0,0,2]]],
  "affine_encoding": "[m,t] sends x_i to (-1)^((m>>i)&1)*x_i+t_i, with zero-based axes.",
  "index": 16,
  "BH": "Orbit space of R^d under the listed generators.",
  "square_axes": [1,3],
  "class": "For square_axes [r,s], take phi_r cup phi_s where phi_i([m,t])=(t_i/2) mod 2."
}'''


def axis(d, i, amount):
    return tuple(amount if j == i else 0 for j in range(d))


def mul(g, h):
    m, t = g
    n, u = h
    return m ^ n, tuple(x - y if m & (1 << i) else x + y
                        for i, (x, y) in enumerate(zip(t, u)))


def image_mod_periods(generators):
    # Modulo translations by 4Z^d, keep the signs and the parity of t/2.
    # Both add by XOR: changing the sign of an even translation is invisible mod 4.
    image = {(0, 0)}
    for m, t in generators:
        p = sum(((x // 2) & 1) << i for i, x in enumerate(t))
        image |= {(n ^ m, q ^ p) for n, q in image}
    return image


def bar_faces(word):
    yield word[1:]
    for i in range(len(word) - 1):
        yield word[:i] + (mul(word[i], word[i + 1]),) + word[i + 2:]
    yield word[:-1]


def cup_value(word, indices):
    # Inhomogeneous bar cup product, with trivial F2 coefficients.
    # Each phi_i is a homomorphism: the sign in the product disappears mod 2.
    return int(all((t[i] // 2) & 1 for (_, t), i in zip(word, indices)))


def square_on_fundamental_class(H, d, r, s):
    identity = (0, (0,) * d)

    def two_cycle(i):
        b = (0, axis(d, i, 2))
        bi = (0, axis(d, i, -2))
        for a in H:
            if b in H and mul(a, b) == mul(bi, a):
                # The boundaries cancel using ab = b^-1 a and bb^-1 = 1.
                return ((a, b), (bi, a), (b, bi))
        raise ValueError("No bar-cycle certificate found for axis %d" % i)

    boundary = set()
    detects_cycle = square = 0
    for left, right in product(two_cycle(r), two_cycle(s)):
        for sites in combinations(range(4), 2):
            a, b = iter(left), iter(right)
            word = tuple(next(a if j in sites else b) for j in range(4))
            for face in bar_faces(word):
                if identity not in face:  # Normalized bar complex of H, not a finite quotient
                    boundary.symmetric_difference_update((face,))
            detects_cycle ^= cup_value(word, (0, 1, 2, 3))
            square ^= cup_value(word, (r, s, r, s))

    # An independent cocycle detects this cycle. Since BH is a closed connected
    # 4-manifold, its unique nonzero mod-2 top homology class is fundamental.
    if d != 4 or boundary or not detects_cycle:
        raise ArithmeticError("The bar chain was not certified as a fundamental cycle.")
    return square


def decide(w):
    d = w["d"]
    nerve = w["flag_complex"]
    vertices = sorted(nerve["vertices"])
    if vertices != list(range(2 * d)):
        return False, "The vertices do not give the specified pairs of axis reflections."

    R = [(1 << (v // 2), axis(d, v // 2, 2 * (v % 2))) for v in vertices]
    missing = {tuple(sorted(edge)) for edge in nerve["missing_edges"]}
    noncommuting = {(a, b) for a, b in combinations(vertices, 2)
                    if mul(R[a], R[b]) != mul(R[b], R[a])}
    if noncommuting != missing:
        return False, "The given reflection action does not realize the specified RACG."

    # The flag completion consists of exactly the vertex sets avoiding missing
    # edges. Every full subcomplex consists of a subset of these same simplices.
    forbidden = [(1 << a) | (1 << b) for a, b in missing]
    faces = (f for f in range(1 << len(vertices))
             if all((f & e) != e for e in forbidden))
    dim = max(bin(f).count("1") - 1 for f in faces)
    if dim > 3:
        raise ValueError("The low-dimensional criterion does not certify this nerve.")

    # Each nonedge pair acts faithfully as C2*C2: its product translates by 2.
    # Different pairs act on disjoint axes and commute, so W is exactly the
    # group of all coordinate sign masks and all even translation vectors.
    H = [(m, tuple(t)) for m, t in w["H_generators"]]
    if any(not 0 <= m < (1 << d) or len(t) != d or any(x % 2 for x in t)
           for m, t in H):
        return False, "A listed generator does not belong to the affine RACG."

    periods = {(0, axis(d, i, 4)) for i in range(d)}
    if not periods <= {mul(g, g) for g in H}:
        raise ValueError("The generator squares do not certify the required period lattice.")
    Wbar = image_mod_periods(R)
    Hbar = image_mod_periods(H)
    index = len(Wbar) // len(Hbar)  # The entire kernel 4Z^d lies in H.

    # A nontranslation has finite order iff t vanishes on all unflipped
    # axes. Such a lift exists iff those entries vanish modulo the periods.
    if any(m and (p & ~m) == 0 for m, p in Hbar):
        return False, "The subgroup contains a nonidentity involution."
    if len(Hbar) == 1:
        # W/4Z^d is abelian of order 2^|vertices|, hence is the abelianization.
        return False, "The subgroup is the commutator subgroup, not another subgroup."

    # The same fixed-point test proves freeness. The lattice gives properness
    # and cocompactness; the invariant unit cubulation descends to a finite CW
    # model of BH because the universal cover R^d is contractible.
    square = square_on_fundamental_class(H, d, *w["square_axes"])
    if not square:
        return False, "The specified degree-two class has zero cup square and gives no obstruction."

    return True, (
        f"Every full subcomplex of the flag nerve has dimension at most {dim} and hence "
        f"has (∗)m; H is torsion-free of index {index} and differs from the commutator subgroup. "
        f"The specified class has Sq² equal to its cup square, which evaluates to {square} "
        "on the mod-2 fundamental class of BH, so stability and Lemma 2.3 rule out (∗)m."
    )


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": STATEMENT, "reason": reason},
                     ensure_ascii=False))
```
