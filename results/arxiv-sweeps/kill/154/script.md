```python
import json
import time
from fractions import Fraction as F

DEADLINE = time.monotonic() + 870


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def verify(w):
    """Check the serialized root against the polynomial and the filled ellipse."""
    check_time()
    a, k, L = F(w["alpha"]), F(w["kappa"]), F(w["lambda_squared"])
    u, v = F(w["omega"]["re"]), F(w["omega"]["im"])
    if w["n"] != 2 or a <= 0 or k == 0 or L != a*a + k*k or u*u + v*v != 1:
        return False

    square = w["z"]["principal_square_root_of"]
    p, q = F(square["re"]), F(square["im"])

    # Evaluate U_2(t) = 2t U_1(t) - U_0(t) at the specified arguments.
    rhs_factor = -(2*k/a)**2 - 1
    if (4*p/a**2 - 1, 4*q/a**2) != (u*rhs_factor, v*rhs_factor):
        return False

    # Independently test the ellipse using Y = (Im z)^2. Since z^2 = p+iq,
    # x^2 = p+Y, so strict exteriority is equivalent to Y > bound.
    K = k*k
    bound = K*(L-p)/(L+K)
    if q == 0:
        return max(0, -p) > bound
    # 4Y(Y+p)-q^2 = 0 has one negative root and one positive root, Y.
    return bound < 0 or 4*bound*(bound+p) < q*q


def search(a, k, checked):
    # Strict reading: omega is any independent unit phase, and equality on
    # the ellipse is allowed. A single admissible exterior zero suffices.
    # At n=1 the only zero is i*k*omega, with ellipse value
    # 1 - (a*Im(omega))^2/(a^2+k^2) <= 1 for every admissible parameter.
    K, L = k*k, a*a + k*k

    # Start at the first unresolved degree; try real phases before nonreal.
    for u, v, label in ((1, 0, "1"), (-1, 0, "-1"), (0, 1, "i")):
        check_time()
        c = a*a/4
        p, q = c - (c+K)*u, -(c+K)*v  # Solving U_2 gives z^2 = p+iq.

        # Both roots have x^2=(R+p)/2, y^2=(R-p)/2, R=sqrt(p^2+q^2).
        # Inclusion is (L+K)R <= h; check the sign before squaring.
        h = 2*L*K + (L-K)*p
        if h >= 0 and (L+K)**2 * (p*p + q*q) <= h*h:
            checked.append(label)
            continue

        w = {
            "n": 2, "alpha": str(a), "kappa": str(k), "lambda_squared": str(L),
            "omega": {"re": str(u), "im": str(v)},
            "z": {"principal_square_root_of": {"re": str(p), "im": str(q)}},
        }
        if not verify(w):
            return "error", None, "The candidate failed independent verification."
        checked.append(label)
        return "counterexample", w, "The specified zero lies strictly outside the filled ellipse."

    return "none_found", None, "No zero lay strictly outside the ellipse in the checked cases."


def main():
    a, k = F(2), F(1, 4)
    checked = []
    try:
        status, witness, note = search(a, k, checked)
    except TimeoutError:
        status, witness, note = "none_found", None, "The time budget expired before a counterexample was verified."
    print(json.dumps({
        "status": status,
        "checked": (f"n=1: all admissible parameters by the linear identity; "
                    f"n=2: both roots at alpha={a}, kappa={k}, "
                    f"omega in [{', '.join(checked)}]"),
        "witness": witness,
        "note": note,
    }))


if __name__ == "__main__":
    main()
```
