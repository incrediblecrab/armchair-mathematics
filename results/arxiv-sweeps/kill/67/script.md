```python
import json
import time

DEADLINE = time.monotonic() + 870


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def finite_screen(g):
    n = 8 * g - 4

    # Zero-based labels here. Simultaneous conjugation preserves both cycle
    # types, and every allowed sigma is conjugate to this representative.
    def sigma(x):
        return x - x % 4 + (x + 1) % 4

    # tau = id forces alpha[sigma^2(x)] = x for every x. Since sigma^2
    # is bijective, this enumerates the entire constrained set: one candidate.
    alpha = [-1] * n
    for x in range(n):
        check_time()
        alpha[sigma(sigma(x))] = x

    for x, y in enumerate(alpha):
        check_time()
        if y < 0 or y == x or alpha[y] != x or sigma(sigma(y)) != x:
            raise ArithmeticError("The forced matching failed its defining constraints.")

    # A permutation is one n-cycle iff the orbit of 0 has length n.
    x = 0
    for length in range(1, n + 1):
        check_time()
        x = sigma(alpha[x])
        if x == 0:
            return length < n
    raise ArithmeticError("The computed face orbit did not close.")


def verify_family():
    # Independent all-genus verification, not an extrapolation of the screen.
    # Label 4*i+j+1 by (i,j), where i is modulo m=2*g-1 and 0 <= j < 4.
    # These are the local tables for sigma and the proposed identity matching;
    # neither changes i. Bijectivity of sigma^2 makes a solution unique.
    s = (1, 2, 3, 0)
    h = (2, 3, 0, 1)
    for j, y in enumerate(h):
        check_time()
        if y == j or h[y] != j or s[s[y]] != j:
            raise ArithmeticError("The identity-type certificate failed.")
        if s[y] != (j - 1) % 4:
            raise ArithmeticError("The certified face permutation is not a blockwise reverse rotation.")

    # Thus phi has exactly m separate 4-cycles, with m >= 3. It remains
    # essential to show Pr(F)>0, or conditioning on F would be undefined.
    # A triple (j,a,b) represents column j and row a*i+b modulo arbitrary m.
    def face_matching(j, a, b):
        if j == 0:
            return 2, a, b + 1
        if j == 2:
            return 0, a, b - 1
        return (j + 2) % 4, -a, -b

    for j in range(4):
        check_time()
        p = (j, 1, 0)
        q = face_matching(*p)
        if q[0] == j or face_matching(*q) != p:
            raise ArithmeticError("The one-face matching is not a fixed-point-free involution.")

    j, a, b = 0, 1, 0
    columns = set()
    for _ in range(4):
        check_time()
        columns.add(j)
        k, a, b = face_matching(j, a, b)
        j = s[k]  # phi = sigma after alpha
    if len(columns) != 4 or (j, a, b) != (0, 1, 2):
        raise ArithmeticError("The one-face certificate failed its first-return calculation.")

    # The first return to column 0 translates i by 2. Since m=2*g-1 is
    # odd, that translation has period m, giving a single orbit of length 4*m.
    # Both specified pairs have positive mass under independent uniform draws.


def search():
    # Strict reading: any family of doubled types is allowed. N copies of 1
    # have total length N and even multiplicity because N=4*(2*g-1).
    checked = "Identity type only; no finite genus completed"
    try:
        for g in range(2, 502):  # Cheapest first, through one beyond the sampled range.
            check_time()
            excluded = finite_screen(g)
            checked = f"Identity type only; exact forced-matching and face tests for every integer 2 <= g <= {g}"
            if not excluded:
                return "none_found", checked, None, "The proposed zero-intersection certificate failed at the last tested genus."
        verify_family()
    except TimeoutError:
        return "none_found", checked, None, "The time budget expired before an all-genus counterexample was verified."
    except ArithmeticError as exc:
        return "error", checked, None, str(exc)

    witness = {
        "domain": "Every integer g >= 2; m = 2*g-1; N = 4*m",
        "theta_N": {"cycle_length": 1, "multiplicity": "N"},
        "labels": "4*i+j+1 for 0 <= i < m and 0 <= j < 4; row arithmetic modulo m",
        "sigma": "(i,j) -> (i,(j+1) mod 4)",
        "unique_alpha_for_theta_N": "(i,j) -> (i,(j+2) mod 4)",
        "alpha_for_F": "For every i, pair (i,0) with (i+1,2) and (i,1) with (-i,3)",
        "ratio": 0,
    }
    return (
        "counterexample",
        checked + "; independent symbolic verification for every integer g >= 2",
        witness,
        "The identity type has positive probability but never occurs on the positive-probability event F, so its ratio is identically zero.",
    )


if __name__ == "__main__":
    status, checked, witness, note = search()
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))
```
