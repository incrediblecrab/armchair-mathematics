```python
# Zhilin Zhang, arXiv:2610.24502v1. Quotations retain the supplied text's
# extracted mathematical notation.
#
# Remark Appendix B.22, scope:
# Guided by it, we record the following reduction framework, valid for
# any affine group G = V ⋊ H ≤ AGL(d, 2) with V ∼    = Fd2 and ∆ = {0, u, v},
# W = span(∆).
#
# (b) Three-way split. With N = K(W ) and K/N ≤ GL(W ) ∼
#                                                          = S3 one
# distinguishes
#                  (I) N = K ̸= 1;
#                  (II) 1 < N < K (with K/N ∼
#                                           = C2 or C3 );
#                  (III) N = 1.
# For (I), if X ̸= ∅ and the fixed-point veto of (a) applies, the witness is vetoed
# by a point of X with r = 1. Case (II) is neither covered by Appendix B.15
# nor by the pure large-kernel case: one must quotient by N and analyse
# K = K/N ≤ S3 together with the action of N on V /W ; the expected
# conclusion is that, absent a fixed-point veto, a K-orbit on V \ W of length
# at least 4 arises. Case (III) is the faithful case of Appendix B.15 (a)–(d).
#
# Appendix B, standing convention:
# Throughout this appendix G = V ⋊ H ≤ AGL(d, p) is an affine permuta-
# tion group on the vector space V = Fdp , H ≤ GL(d, p), and ∆ = {0, u, v} ⊂ V
# is a three-point subset.
#
# Lemma 2.2, proof:
# (v, g0 ) ∈ GO iff {v, g0 (u) + v, g0 (w) + v} = {0, u, w}.
#
# Lemma Appendix B.1, notation:
# write S = ∆ ∪ {w}, K = G∆ and C = GS . Then
#   (i) J := K ∩ C = Kw = G∆,w , the stabilizer in K of the point w;
#  (ii) with t(w) := |wK | = |K : J| and r(w) := |∆C | = |C : J| one has
#       |C|/|K| = r(w)/t(w), and in particular |C| ≤ |K| ⇐⇒ r(w) ≤ t(w);
# (iii) r(w) ∈ {1, 2, 3, 4}: r(w) is the size of the orbit of the three-subset ∆
#       under the induced action of C on the four three-subsets of S.
#
# Remark Appendix B.18, definition of N:
# “With N = K(W ) the pointwise stabilizer of W in K,”
#
# Remark Appendix B.22(a):
# (a) Fixed-point veto as a covering criterion. Let K = G∆ and X =
# FixV (K) \ W . For w ∈ X we have K ≤ Cw := G∆∪{w} , t(w) = 1 and
# r(w) = [Cw : K]; hence r(w) = 1 if and only if Cw = K. The fixed-point veto
# therefore holds provided X is not covered by the sets {x ∈ X : g ∈ G∆∪{x} }
# for g ∈ G \ K. A caveat is essential: one cannot check only the quotient
# GW /K, because an element g ∈ Cw may map w into W while mapping
# some point of W to w, so g need not lie in GW ; the “extra stabiliser” must
# be checked inside the full four-point stabiliser Cw .

import json


PAPER_STATEMENT = r"""(b) Three-way split. With N = K(W ) and K/N ≤ GL(W ) ∼
                                                         = S3 one
distinguishes
                 (I) N = K ̸= 1;
                 (II) 1 < N < K (with K/N ∼
                                          = C2 or C3 );
                 (III) N = 1.
For (I), if X ̸= ∅ and the fixed-point veto of (a) applies, the witness is vetoed
by a point of X with r = 1. Case (II) is neither covered by Appendix B.15
nor by the pure large-kernel case: one must quotient by N and analyse
K = K/N ≤ S3 together with the action of N on V /W ; the expected
conclusion is that, absent a fixed-point veto, a K-orbit on V \ W of length
at least 4 arises. Case (III) is the faithful case of Appendix B.15 (a)–(d)."""

WITNESS = r'''{
  "d": 7, "a": 1, "b": 2, "D": [0, 1, 2],
  "encoding": "Bit j is coordinate j over F2; column j encodes A(e_j).",
  "H_generators_columns": [
    [1, 3, 4, 8, 16, 32, 64],
    [1, 2, 5, 8, 16, 32, 64],
    [1, 2, 4, 9, 16, 32, 64],
    [1, 2, 4, 8, 17, 32, 64],
    [1, 2, 4, 8, 16, 33, 64],
    [1, 2, 4, 8, 16, 32, 65]
  ]
}'''


def decide(data):
    d, a, b = data["d"], data["a"], data["b"]
    n = 1 << d
    V = set(range(n))
    D = set(data["D"])
    if len(D) != 3 or D != {0, a, b} or not D <= V:
        return False, "D is not a three-point subset of V of the required form."
    W = {0, a, b, a ^ b}

    generators = []
    for columns in data["H_generators_columns"]:
        if len(columns) != d or any(col not in V for col in columns):
            return False, "A supplied column list does not define a linear map on V."
        images = [0]
        for col in columns:
            images += [y ^ col for y in images]
        if set(images) != V:
            return False, "A supplied generator is not invertible on V."
        generators.append(tuple(images))

    identity = tuple(range(n))
    H = {identity}
    pending = [identity]
    while pending:
        A = pending.pop()
        for B in generators:
            BA = tuple(B[y] for y in A)
            if BA not in H:
                H.add(BA)
                pending.append(BA)

    def set_stabilizer(S):
        # All sets tested contain 0, so an affine stabilizer element has
        # translation c = g(0) in S. Bijectivity makes inclusion sufficient.
        return {
            (A, c) for A in H for c in S
            if all((A[x] ^ c) in S for x in S)
        }

    K = set_stabilizer(D)
    N = {(A, c) for A, c in K if all((A[x] ^ c) == x for x in W)}

    # K preserves the affine span W of D, so N is a restriction kernel.
    # A quotient of order 2 or 3 is necessarily cyclic.
    if len(N) <= 1 or len(K) not in (2 * len(N), 3 * len(N)):
        return False, f"|N|={len(N)} and |K|={len(K)} do not meet case (II)."

    t = {w: len({A[w] ^ c for A, c in K}) for w in V - W}
    X = [w for w in t if t[w] == 1]
    veto_count = sum(set_stabilizer(D | {w}) == K for w in X)
    longest = max(t.values(), default=0)

    refutes = veto_count == 0 and longest < 4
    reason = (
        f"Case (II) applies: |N|={len(N)}, |K|={len(K)}, and K/N is cyclic "
        f"of order {len(K) // len(N)}. Among the {len(t)} off-plane points, "
        f"{len(X)} are fixed by K and {veto_count} give a fixed-point veto; "
        f"the largest off-plane K-orbit has length {longest}."
    )
    return refutes, reason


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT,
                      "reason": reason}, ensure_ascii=False))
```
