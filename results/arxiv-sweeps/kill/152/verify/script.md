```python
import json
from math import gcd

WITNESS = r'''{
    "k": "F_2",
    "ell": 2,
    "C": "ell-tuples of finite-dimensional k-vector spaces with componentwise linear maps",
    "O_dimensions": [1, 0],
    "s": "(sV)_i = V_((i-1) mod ell), with the same rotation on maps",
    "n": 2,
    "m": 0,
    "M_dimensions": [0, 1]
}'''


def rotate(components, exponent):
    ell = len(components)
    return tuple(components[(i - exponent) % ell] for i in range(ell))


def identity_rows(dims):
    # Each integer encodes one matrix row over F_2, one bit per column.
    return tuple(tuple(1 << r for r in range(d)) for d in dims)


def covered_components(o, step, m):
    ell = len(o)
    period = ell // gcd(ell, step)  # Rotation fixes every index after this many steps.

    def source(j):
        return rotate(o, -step * j)

    # For any epi f:A->B, Hom(X,f) acts on matrix columns by applying
    # f_i to each of the X_i columns at i. Each f_i is onto, so every
    # column lifts independently. This proves the epi test in every degree.

    # In positive degree 'period', u = id_O is a section X(period)->O.
    if source(period) != o:
        raise ArithmeticError("The period section has the wrong source.")
    u = identity_rows(o)

    covered = set()
    for j in range(m, m + period):
        x, y = source(j), source(j + period)
        # Multiplication on Hom(X(j),M) sends f to f composed with the
        # shifted u. Check that this is precomposition with the identity.
        if x != y or rotate(u, -step * j) != identity_rows(y):
            raise ArithmeticError("The period section does not act by identity.")
        covered.update(i for i, d in enumerate(x) if d > 0)

    # The block contains every residue for ANY integer m. Powers of u
    # therefore generate the entire tail from bases of this finite block
    # of finite-dimensional Hom spaces, for every target M.
    #
    # At a covered index, projection onto one coordinate surjects onto
    # its simple object. Finite sums give every target supported on the
    # covered indices; outside them every map from every source is zero.
    return covered


def check(w):
    if (w["k"] != "F_2" or
        w["C"] != "ell-tuples of finite-dimensional k-vector spaces with componentwise linear maps" or
        w["s"] != "(sV)_i = V_((i-1) mod ell), with the same rotation on maps"):
        raise ValueError("Unsupported field, category, or shift.")

    ell, n, m = w["ell"], w["n"], w["m"]
    if any(type(x) is not int for x in (ell, n, m)) or ell < 1 or n < 1:
        raise ValueError("Invalid period, power, or tail bound.")
    o, target = tuple(w["O_dimensions"]), tuple(w["M_dimensions"])
    if (len(o) != ell or len(target) != ell or
        any(type(d) is not int or d < 0 for d in o + target)):
        raise ValueError("Invalid dimension vector.")

    indices = set(range(ell))
    if covered_components(o, 1, m) != indices:
        return False, "The original shift misses a simple quotient and is not ample."

    missing = indices - covered_components(o, n, m)
    if not missing:
        return False, f"Both s and s^{n} are ample."

    for i, d in enumerate(target):
        if i in missing and d > 0:
            return True, (
                f"s is ample, but every source for s^{n} with j >= {m} vanishes "
                f"in component {i}, so no sum of them surjects onto M there."
            )
    return True, f"s is ample, but s^{n} misses the simple quotient at component {min(missing)}."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
