```python
# Keith McNulty, arXiv:2610.39021v3, §10.1, p. 23:
# “It would follow from an inertness property: for a cycle γ on T ⊂ [n], a
# point k ∉ T at distance at least 2 from T appears to be a fixed point of
# every w in the support of xᵧ det x[Tᶜ, Tᶜ], with deletion of k giving the
# corresponding coefficients in Sₙ₋₁, if min T < k < max T, or no two
# elements of T are adjacent, or γ is an adjacent transposition and k is at
# distance at least 3 (checked for 2- and 3-cycles with n ≤ 8).”
#
# §1: “For a function f : S_n → ℝ and an n × n matrix x put
# d_f(x) = ∑_{σ∈S_n} f(σ) x_{1,σ(1)} ⋯ x_{n,σ(n)}.”
# “Let P_{v,w}(q) be the Kazhdan–Lusztig polynomials of S_n, and let
# C′_w(1) = ∑_{v≤w} P_{v,w}(1) v be the Kazhdan–Lusztig basis of ℤ[S_n]
# at q = 1.”
#
# §2.2: “Rhoades and Skandera [30] define
# Imm_w(x) = ∑_{v≥w} (−1)^{ℓ(v)−ℓ(w)} P_{w₀v,w₀w}(1) x_{1,v(1)} ⋯ x_{n,v(n)}.”
# “for every f : S_n → ℝ, extended linearly to ℝ[S_n],
# (2)  d_f = ∑_{w∈S_n} f(C′_w(1)) Imm_w.”
# “For a square submatrix x[R, C] we index its Kazhdan–Lusztig immanants by
# S_{|R|}, through the order-preserving bijections of R and C with [|R|],
# and call a polynomial KL-positive on x[R, C] if it is a non-negative real
# combination of these.”
#
# Theorem 3.1(2): “for every bijection γ of a set T ⊆ [n], xᵧ det x[Tᶜ, Tᶜ]
# is KL-positive, where xᵧ = ∏_{t∈T} x_{t,γ(t)};”
# §4.3: “Permutations are maps from positions to values, and
# (ρπ)(x) = ρ(π(x)).”
# Proof of Lemma 4.5: “Let std_v : [m] \ {v} → [m − 1] and
# std_c : [m] \ {c} → [m − 1] be the order-preserving bijections, so that
# π′ = std_c ◦ π ◦ std_v⁻¹.”
# §7.2: “Let s = s_l = (l l+1), so that ws exchanges the entries in
# positions l, l + 1.”

import json
from collections import defaultdict
from functools import lru_cache
from itertools import permutations

PAPER_STATEMENT = (
    "It would follow from an inertness property: for a cycle γ on T ⊂ [n], "
    "a point k ∉ T at distance at least 2 from T appears to be a fixed point "
    "of every w in the support of xᵧ det x[Tᶜ, Tᶜ], with deletion of k giving "
    "the corresponding coefficients in Sₙ₋₁, if min T < k < max T, or no "
    "two elements of T are adjacent, or γ is an adjacent transposition and k "
    "is at distance at least 3 (checked for 2- and 3-cycles with n ≤ 8)."
)

WITNESS = """{"n": 7, "T": [1, 2, 3, 7], "gamma_cycle": [1, 2, 3, 7],
"k": 5, "w_one_line": [4, 5, 7, 2, 3, 6, 1], "A": 1, "required_A": 0}"""


@lru_cache(maxsize=None)
def inversions(p):
    return sum(x > y for i, x in enumerate(p) for y in p[i + 1:])


def swap(p, i):
    return p[:i] + (p[i + 1], p[i]) + p[i + 2:]


@lru_cache(maxsize=None)
def kl_column(w):
    """Return (v, j) -> [q^j] P_{v,w}(q), omitting zero coefficients."""
    i = next((i for i in range(len(w) - 1) if w[i] > w[i + 1]), None)
    if i is None:
        return {(w, 0): 1}

    y = swap(w, i)
    length_y = inversions(y)
    out = defaultdict(int)

    # B_w = q^(length(w)/2) C'_w = sum_v P_{v,w}(q) T_v.
    # Form B_y (1 + T_s), where ys = w. Right multiplication of T_z
    # gives T_z + T_zs on an ascent, and q(T_z + T_zs) on a descent.
    for (z, j), c in kl_column(y).items():
        descent = z[i] > z[i + 1]
        degree = j + int(descent)
        out[z, degree] += c
        out[swap(z, i), degree] += c

        # The KL multiplication rule subtracts mu(z,y) q^(j+1) B_z
        # precisely for these descents, with mu(z,y) = [q^j] P_{z,y}.
        if descent and length_y - inversions(z) == 2 * j + 1:
            for (v, h), b in kl_column(z).items():
                out[v, h + j + 1] -= c * b

    return {key: c for key, c in out.items() if c}


def signed_terms(w, cycle):
    """Determinant expansion paired with C'_w(1), by equation (2)."""
    at_one = defaultdict(int)
    for (v, _degree), c in kl_column(w).items():
        at_one[v] += c

    labels = range(1, len(w) + 1)
    complement = tuple(t for t in labels if t not in cycle)
    sigma = list(labels)
    for t, image in zip(cycle, cycle[1:] + cycle[:1]):
        sigma[t - 1] = image

    for images in permutations(complement):
        for t, image in zip(complement, images):
            sigma[t - 1] = image
        # Only the complementary determinant supplies a sign.
        sign = -1 if inversions(images) % 2 else 1
        yield sign * at_one.get(tuple(sigma), 0)


def decide(data):
    n, k = data["n"], data["k"]
    labels = tuple(range(1, n + 1))
    t = tuple(sorted(data["T"]))
    cycle = tuple(data["gamma_cycle"])
    w = tuple(data["w_one_line"])

    if n < 1 or tuple(sorted(w)) != labels:
        return False, "The one-line word is not a permutation of [n]."
    if not t or len(set(t)) != len(t) or not set(t) < set(labels):
        return False, "T does not specify a nonempty proper subset of [n]."
    if tuple(sorted(cycle)) != t:
        return False, "The cycle does not list exactly the elements of T once each."
    if k not in labels or k in t:
        return False, "The proposed point is not in [n] outside T."

    distance = min(abs(k - v) for v in t)
    if distance < 2:
        return False, f"The distance from {k} to T is {distance}, less than 2."
    if t[0] < k < t[-1]:
        clause = f"{t[0]} < {k} < {t[-1]}"
    elif all(b - a > 1 for a, b in zip(t, t[1:])):
        clause = "no two elements of T are adjacent"
    elif len(t) == 2 and t[1] == t[0] + 1 and distance >= 3:
        clause = "the cycle is an adjacent transposition at distance at least 3"
    else:
        return False, "None of the three alternative conditions holds."

    context = (
        f"The {len(cycle)}-cycle qualifies: {clause}, and the distance "
        f"from {k} to T is {distance}. "
    )
    terms = tuple(signed_terms(w, cycle))
    actual = sum(terms)
    if w[k - 1] != k:
        return actual != 0, context + (
            f"The signed KL contributions {terms} give coefficient {actual}, "
            f"while inertness requires 0 because w({k}) = {w[k - 1]}."
        )

    # For a fixed point, deleting its position also deletes its value.
    smaller_w = tuple(v - (v > k) for v in w if v != k)
    smaller_cycle = tuple(v - (v > k) for v in cycle)
    required = sum(signed_terms(smaller_w, smaller_cycle))
    return actual != required, context + (
        f"The coefficient at w is {actual} and the corresponding coefficient "
        f"after deleting the fixed point is {required}."
    )


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT,
                      "reason": reason}, ensure_ascii=False))
```
