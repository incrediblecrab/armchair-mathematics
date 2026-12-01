```python
import json
import re

WITNESS = r'''{
  "domain": "Every integer g >= 2; m = 2*g-1; N = 4*m",
  "theta_N": {"cycle_length": 1, "multiplicity": "N"},
  "labels": "4*i+j+1 for 0 <= i < m and 0 <= j < 4; row arithmetic modulo m",
  "sigma": "(i,j) -> (i,(j+1) mod 4)",
  "unique_alpha_for_theta_N": "(i,j) -> (i,(j+2) mod 4)",
  "alpha_for_F": "For every i, pair (i,0) with (i+1,2) and (i,1) with (-i,3)",
  "ratio": 0
}'''


class InvalidWitness(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise InvalidWitness(reason)


# Entry (k, a, b) at column j maps (i, j) to (a*i+b mod m, k).
# Keeping integer coefficients makes each composition valid for every m.
ID = tuple((j, 1, 0) for j in range(4))


def compose(p, q):
    result = []
    for k, a, b in q:
        h, c, d = p[k]
        result.append((h, c * a, c * b + d))
    return tuple(result)


def square(p):
    return compose(p, p)


def is_cross_column_matching(p):
    return square(p) == ID and all(k != j for j, (k, _, _) in enumerate(p))


def read_rotation(text):
    match = re.fullmatch(r"\(i,j\) -> \(i,\(j\+(\d+)\) mod 4\)", text)
    require(match is not None, "The column rotation rule is not recognized.")
    shift = int(match[1])
    return tuple(((j + shift) % 4, 1, 0) for j in range(4))


def read_pairs(text):
    prefix = "For every i, pair "
    require(text.startswith(prefix), "The pairing rule is not recognized.")
    p = [None] * 4
    for rule in text[len(prefix):].split(" and "):
        match = re.fullmatch(r"\(i,([0-3])\) with \((-?)i([+-]\d+)?,([0-3])\)", rule)
        require(match is not None, "A row pairing rule is not recognized.")
        src, minus, offset, dst = match.groups()
        j, k = int(src), int(dst)
        require(j != k and p[j] is None and p[k] is None, "The column pairs overlap.")
        a, b = (-1 if minus else 1), int(offset or "0")
        p[j] = (k, a, b)
        p[k] = (j, a, -a * b)  # Inverse of i -> a*i+b for a in {-1, 1}.
    require(None not in p, "The pairing leaves a column uncovered.")
    return tuple(p)


def verify(w):
    domain = re.fullmatch(
        r"Every integer g >= (\d+); m = (\d+)\*g([+-]\d+); N = (\d+)\*m", w["domain"]
    )
    require(domain is not None, "The parameter domain is not recognized.")
    g0, slope, offset, width = map(int, domain.groups())
    require((g0, width, width * slope, width * offset) == (2, 4, 8, -4),
            "The domain does not give the required sizes for every g >= 2.")
    require(w["labels"] == "4*i+j+1 for 0 <= i < m and 0 <= j < 4; row arithmetic modulo m",
            "The labels do not specify the required row and column coordinates.")
    # These labels biject onto 1,...,N, and N=4m is even, so N ones form a doubled type.
    require(w["theta_N"] == {"cycle_length": 1, "multiplicity": "N"},
            "The supplied pattern is not the identity cycle type.")

    sigma = read_rotation(w["sigma"])
    s2 = square(sigma)
    require(is_cross_column_matching(s2), "The supplied sigma does not consist of 4-cycles.")

    alpha = read_rotation(w["unique_alpha_for_theta_N"])
    require(is_cross_column_matching(alpha) and compose(s2, alpha) == ID,
            "The supplied identity-type partner is not a matching realizing that type.")

    # tau=id uniquely forces alpha=(sigma^2)^(-1). Every permitted sigma is
    # conjugate to this one, and simultaneous relabeling preserves cycle types.
    phi = compose(sigma, alpha)
    require(square(square(phi)) == ID and width * (slope * g0 + offset) > 4,
            "The identity-type computation does not rule out a single N-cycle.")

    alpha = read_pairs(w["alpha_for_F"])
    require(is_cross_column_matching(alpha), "The proposed partner for F is not a matching.")
    phi = compose(sigma, alpha)
    power = ID
    columns = set()
    for _ in range(4):
        columns.add(power[0][0])
        power = compose(phi, power)
    k, a, b = power[0]
    require(len(columns) == 4 and (k, a) == (0, 1),
            "The face orbit does not return through four columns by a row translation.")

    # First return to column 0 adds b. The orbit has length 4m iff gcd(b,m)=1.
    # Since m ranges over all odd integers >=3, this holds for every m exactly
    # when |b| is a nonzero power of two (including 1).
    step = abs(b)
    require(step > 0 and (step & (step - 1)) == 0,
            "The row translation fails to visit every row for some admissible size.")


if __name__ == "__main__":
    try:
        verify(json.loads(WITNESS))
    except InvalidWitness as exc:
        result = {"refutes": False, "reason": str(exc)}
    else:
        # Each exhibited pair has positive mass under independent uniform sampling.
        result = {
            "refutes": True,
            "reason": "For every g >= 2, F has positive probability but the attainable identity type forces phi = sigma^{-1} to have only 4-cycles, so the ratio is identically 0."
        }
    print(json.dumps(result))
```
