```python
# Conjecture 2. For every prime n the Griggs–Killian–Savage chains (with 0n and 1n removed)
# extend to a Hamilton cycle of Qn .
#
# Section 1:
# The problem is therefore exactly the Hamiltonicity of the necklace
# graph Qn , whose vertices are the nonconstant necklaces of length n and whose edges join necklaces
# having representatives at Hamming distance one.
#
# Section 2:
# Words are x = x1 x2 · · · xn , and ρ(x) = x2 · · · xn x1 is the left rotation; ⟨x⟩ denotes the necklace
# (rotation class) of x, and ei the word with a single 1 in position i.
#
# Lemma 1, proof:
# Let N0 , . . . , Nm−1 be the cycle, m = (2n − 2)/n. Choose w0 ∈ N0 and, inductively, bits
# bi with wi+1 = wi ⊕ ebi ∈ Ni+1 for i < m − 1; finally choose bm−1 with wm−1 ⊕ ebm−1 ∈ N0 , say
# wm−1 ⊕ ebm−1 = ρs (w0 ).
#
# Section 5:
# Symmetric chains. Griggs, Killian and Savage [4] (see also [7]) gave, for prime n, a rotation-
# invariant symmetric chain decomposition of the Boolean lattice; it induces a decomposition of
# Qn into paths.

import json
from itertools import product
from math import isqrt

STATEMENT = """Conjecture 2. For every prime n the Griggs–Killian–Savage chains (with 0n and 1n removed)
extend to a Hamilton cycle of Qn ."""

WITNESS = '{"n": 2, "all_vertices_by_least_rotation": ["01"]}'


def decide(witness):
    n = witness["n"]
    if n < 2 or any(n % d == 0 for d in range(2, isqrt(n) + 1)):
        return False, f"{n} is not prime."

    classes = {}
    for bits in product("01", repeat=n):
        if "0" not in bits or "1" not in bits:
            continue
        word = "".join(bits)
        least = min(word[i:] + word[:i] for i in range(n))
        classes.setdefault(least, []).append(word)

    claimed = witness["all_vertices_by_least_rotation"]
    if len(claimed) != 1 or set(claimed) != set(classes):
        return False, "The claimed singleton does not match the complete vertex set."

    # The only induced chain is a singleton. Its only possible cyclic
    # ordering needs a closing edge from that necklace to itself.
    vertex = claimed[0]
    reps = classes[vertex]
    distances = {
        sum(a != b for a, b in zip(u, v))
        for u in reps
        for v in reps
    }
    return 1 not in distances, (
        f"{n} is prime, and the necklace of {vertex} is the sole vertex of Q{n}. "
        f"Its representative pairs attain Hamming distances {sorted(distances)}, "
        "whereas a Hamilton cycle extending the chain requires distance one to close."
    )


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": STATEMENT, "reason": reason},
                     ensure_ascii=False))
```
