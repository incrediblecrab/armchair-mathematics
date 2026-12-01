```python
import json
import time

DEADLINE = time.monotonic() + 870  # Clock readings never enter an algebraic test.
THETA = "theta=sum_{i>=1} c_i*X^(-i); for i=2^h*(2*m+1), c_i=(m mod 2) in F_3"
T = 7

# Infinite admissibility certificate, not an inference from a finite prefix:
# Adiceam, Nesharim and Lunnon, "On the t-adic Littlewood conjecture",
# prove the paper-folding bound over F_3. A weakened degree form for their
# series F is: the first negative coefficient of N*F that is nonzero has
# index <= deg(N)-v_X(N)+5, for EVERY nonzero polynomial N.
# Taking N=X^k*S gives deg(N)-v_X(N) <= deg(S) for every k >= 0.
#
# THETA uses the positive-index, binary coding of regular paper-folding.
# Swapping binary labels or changing from signed labels is an affine
# recoding G=u*F+v/(X-1), u != 0. This costs at most two degrees:
# (X-1)*S*X^k*G agrees modulo polynomials with u*(X-1)*S*X^k*F,
# and multiplying by X-1 increases the fractional norm by at most |X|.
# Dropping an initial symbol shifts k; prepending one costs at most one
# degree (multiply by X). Thus 5+2+1=T+1 suffices in this convention.
#
# Strict reading: equality is entrywise for the infinite matrices. Q is
# unrestricted; an undefined product cannot witness equality.


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def probe(a, b):
    # p=X^2+aX+b over the prime field F_3.
    for x in range(3):
        tick()
        if (x*x + a*x + b) % 3 == 0:
            return None  # Reducible quadratic, outside the domain.

    for r in range(1, T + 2):  # S=1, k=0 guarantees a nonzero digit here.
        tick()
        odd = r // (r & -r)
        digit = (odd // 2) % 2
        if digit:
            # p^(-i) starts at X^(-2i) with coefficient 1. Hence no
            # positive power of 1/p contributes to P[:,0], while the
            # i=r summand contributes the leading term of theta_tilde.
            return {
                "field": "F_3",
                "theta": THETA,
                "t": T,
                "p_coefficients_low_to_high": [b, a, 1],
                "first_nonzero_i": r,
                "entry_zero_based": [2*r - 1, 0],
                "lhs": 0,
                "rhs": digit,
            }
    raise ValueError("the coefficient generator contradicts the admissibility bound")


def verify(w):
    if (w["field"], w["theta"], w["t"]) != ("F_3", THETA, T):
        raise ValueError("the data do not identify the certified series")
    b, a, lead = w["p_coefficients_low_to_high"]
    if lead != 1 or not (0 <= a < 3 and 0 <= b < 3):
        raise ValueError("invalid monic quadratic over F_3")

    # Independent irreducibility check: rule out every (X+u)(X+v).
    for u in range(3):
        tick()
        for v in range(3):
            tick()
            if (u + v) % 3 == a and u*v % 3 == b:
                raise ValueError("the witness polynomial factors")

    r = w["first_nonzero_i"]
    row, col = w["entry_zero_based"]
    if not (1 <= r <= T + 1 and row == 2*r - 1 and col == 0):
        raise ValueError("invalid witness coordinate")
    n = row + col + 1

    # Direct coefficient computation in F_3[z]/(z^(n+1)), z=1/X.
    # If prev=p^(-(i-1)), then (1+a*z+b*z^2)*cur=z^2*prev.
    prev = [1] + [0]*n
    digits = [0]*(n + 1)
    rhs = 0
    for i in range(1, n + 1):
        tick()
        digits[i] = digits[i//2] if i % 2 == 0 else int(i % 4 == 3)
        cur = [0]*(n + 1)
        for j in range(n + 1):
            tick()
            s = prev[j-2] if j >= 2 else 0
            if j >= 1:
                s -= a*cur[j-1]
            if j >= 2:
                s -= b*cur[j-2]
            cur[j] = s % 3
        if i == 1 and (cur[0] != 0 or cur[1] != 0):
            raise ValueError("1/p is not zero modulo z^2")
        rhs = (rhs + digits[i]*cur[n]) % 3
        prev = cur

    # The i=1 check proves 1/p is a multiple of z^2, so ALL its positive
    # powers have zero z coefficient, not just the powers computed above.
    # Thus either defined association of Q M_theta P has zero column 0.
    # Also i>n cannot contribute to [z^n]theta_tilde, so rhs is exact.
    if any(digits[1:r]) or digits[r] == 0:
        raise ValueError("independent digit recurrence disagrees on the first nonzero index")
    if w["lhs"] != 0 or w["rhs"] != rhs or rhs == 0:
        raise ValueError("direct coefficient verification did not confirm the mismatch")


def main():
    completed = 0
    witness = None
    status = "none_found"
    note = "No mismatch was found in the completed cases."
    try:
        # Start beyond the linear result with degree two, binomials first.
        # Constant term zero is excluded because X would divide p.
        for index in range(6):
            tick()
            a, offset = divmod(index, 2)
            candidate = probe(a, offset + 1)
            if candidate is not None:
                verify(candidate)
                witness = candidate
                status = "counterexample"
                note = "Every defined left-hand side has zero first column, but the verified right-hand entry is nonzero."
            completed += 1
            if witness is not None:
                break
    except TimeoutError:
        note = "The time limit stopped the search before another case was completed."
    except ValueError as exc:
        status = "error"
        note = f"Certificate check failed: {exc}."

    checked = (
        f"{THETA}; t={T}; completed the first {completed} of 6 monic quadratics "
        "X^2+aX+b in lexicographic (a,b) order on {0,1,2} x {1,2}; "
        "screened for irreducibility, then tested entry (2r-1,0) for every Q, "
        "where r is the first nonzero coefficient index"
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
