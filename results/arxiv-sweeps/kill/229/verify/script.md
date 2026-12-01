```python
import json
import re
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement

WITNESS = r'''{
  "ring": "Q[x0,...,x2]",
  "generator_images_factor_indices_or_null": [null, [0, 0], [1, 1]],
  "pi_index": 0,
  "slice_numerator_index": 1,
  "degree": 3,
  "term_encoding": "[rational coefficient, variable-index word]",
  "invariant": [["-3", [0, 0, 2]], ["1", [1, 1, 1]]],
  "quotient_primitive": [["1", [1, 2]]],
  "residual_class": [["1", [1, 1, 1]]],
  "covector_on_D_squared": [["-1/4", [0, 0, 1, 1]]],
  "covector_on_reduced_D": [["1", [1, 1, 1]]]
}'''


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def combine(terms):
    coefficients = defaultdict(Fraction)
    for monomial, coefficient in terms:
        coefficients[monomial] += coefficient
    return {m: c for m, c in coefficients.items() if c}


def pair(covector, polynomial):
    return sum(c * polynomial.get(m, 0) for m, c in covector.items())


def verify(w):
    ring = re.fullmatch(r"Q\[x0,\.\.\.,x([0-9]+)\]", w["ring"])
    require(ring is not None, "The ring is not in the stated polynomial-ring format.")
    n = int(ring.group(1)) + 1

    def index(i):
        require(type(i) is int and 0 <= i < n, "A variable index is invalid.")
        return i

    def word(indices):
        return tuple(sorted(index(i) for i in indices))

    def read(key):
        return combine((word(indices), Fraction(c)) for c, indices in w[key])

    images = [None if v is None else word(v)
              for v in w["generator_images_factor_indices_or_null"]]
    require(len(images) == n, "The generator images do not match the ring.")
    # Strict triangularity on polynomial generators implies local nilpotence.
    require(all(j < i for i, v in enumerate(images) if v is not None for j in v),
            "The generator images are not triangular.")

    def D(f):
        return combine(
            (tuple(sorted(m[:j] + images[i] + m[j + 1:])), c)
            for m, c in f.items()
            for j, i in enumerate(m)
            if images[i] is not None
        )

    pi = index(w["pi_index"])
    s = index(w["slice_numerator_index"])
    # The coordinate x_pi is prime; if D(x_s) = x_pi^k then D(x_s/x_pi^k) = 1.
    require(images[pi] is None, "The proposed prime is not invariant.")
    den = images[s]
    require(s != pi and den and set(den) == {pi},
            "The proposed slice does not have a noncanceling divisor denominator.")

    def reduce_mod_pi(f):
        return {m: c for m, c in f.items() if pi not in m}

    invariant = read("invariant")
    target = reduce_mod_pi(read("residual_class"))
    primitive = reduce_mod_pi(read("quotient_primitive"))
    require(not D(invariant), "The proposed invariant has nonzero derivative.")
    require(reduce_mod_pi(invariant) == target,
            "The invariant does not reduce to the claimed class.")
    require(reduce_mod_pi(D(primitive)) == target,
            "The quotient primitive does not differentiate to the claimed class.")

    degrees = {len(m) for m in target}
    require(degrees == {w["degree"]},
            "The residual class is not nonzero and homogeneous of the stated degree.")
    shifts = {len(v) - 1 for v in images if v is not None}
    require(len(shifts) == 1, "The derivation does not have a single total-degree shift.")
    source_degree = degrees.pop() - shifts.pop()

    u = read("covector_on_D_squared")
    v = read("covector_on_reduced_D")
    require(pair(v, target) != 0, "The quotient covector annihilates the residual class.")

    # A plinth lift would give D²g = 0 and Dg mod pi = target. Since D shifts
    # degree uniformly and reduction preserves degree, the source_degree
    # component of g would satisfy both equations on its own.
    if source_degree >= 0:
        for m in combinations_with_replacement(range(n), source_degree):
            dg = D({m: Fraction(1)})
            require(pair(u, D(dg)) + pair(v, reduce_mod_pi(dg)) == 0,
                    "The proposed covector identity fails on a source monomial.")


if __name__ == "__main__":
    try:
        verify(json.loads(WITNESS))
    except ValueError as error:
        result = {"refutes": False, "reason": str(error)}
    else:
        result = {
            "refutes": True,
            "reason": "The class has an invariant lift and a quotient primitive, but the covector identity excludes every lift in the global plinth."
        }
    print(json.dumps(result))
```
