```python
import sys
import time

sys.dont_write_bytecode = True
DEADLINE = time.monotonic() + 870

import json
from fractions import Fraction as Q


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


# Direct verifier arithmetic in Q(omega): (a,b) means a+b*omega,
# where omega^2 = -1-omega. The search recurrence does not use this code.
def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c - b * d


def matmul(a, b):
    return tuple(
        tuple(add(mul(a[i][0], b[0][j]), mul(a[i][1], b[1][j]))
              for j in (0, 1))
        for i in (0, 1)
    )


def verify(m, predicted_square):
    check_time()
    gamma = ((m, -1), (1, 0))  # T^m S in SL_2(Z), including its sign
    (a, b), (c, d) = gamma
    t = a + d
    disc = t * t - 4
    if a * d - b * c != 1 or t <= 2 or disc <= 0:
        raise ArithmeticError("gamma is not in the stated domain")

    # x=(t+sqrt(disc))/2 is real and positive, and x^2=t*x-1.
    # Reduce c*x^2+(d-a)*x-b and check c*x+d=x>0 (strictly off the cut).
    if (c * t + d - a, -c - b) != (0, 0) or (c, d) != (1, 0):
        raise ArithmeticError("the chosen root is not an admissible fixed point")

    z, one, w = (0, 0), (1, 0), (0, 1)
    identity = ((one, z), (z, one))
    s = ((z, one), (one, z))
    p = ((one, (Q(1, 2), 0)), (z, one))
    pinv = ((one, (Q(-1, 2), 0)), (z, one))
    r = matmul(matmul(p, ((w, z), (z, mul(w, w)))), pinv)

    # These are all defining relations of PSL_2(Z); they imply invertibility.
    # Pullback gives a representation of SL_2(Z), so the constant matrices
    # are holomorphic on each prescribed cut plane and obey the cocycle law.
    if matmul(s, s) != identity or matmul(matmul(r, r), r) != identity:
        raise ArithmeticError("the matrices fail the presentation relations")

    image_t = matmul(s, r)  # R=ST and S^{-1}=S in PSL_2(Z)
    image_gamma = s
    for _ in range(m):
        check_time()
        image_gamma = matmul(image_t, image_gamma)

    trace = add(image_gamma[0][0], image_gamma[1][1])
    square = mul(trace, trace)
    if square != (predicted_square, 0) or square[0].denominator == 1:
        raise ArithmeticError("direct word multiplication did not confirm the obstruction")

    u, v = trace
    return {
        "cocycle": {
            "rule": "Omega_h(tau)=rho([h]) on its cut plane, with [h] the PSL2(Z) class",
            "generators": "S=((0,-1),(1,0)), T=((1,1),(0,1)), R=ST",
            "omega": "(-1+i*sqrt(3))/2",
            "rho_S": [[0, 1], [1, 0]],
            "rho_R": [["omega", "(omega^2-omega)/2"], [0, "omega^2"]],
        },
        "gamma": gamma,
        "tau_star": f"({t}+sqrt({disc}))/2",
        "n": 1,
        "trace": str(u) if v == 0 else f"({u})+({v})*omega",
    }


def search():
    # Strict reading: no arithmetic-origin condition on a holomorphic cocycle.
    # Extend the reported evidence in the cocycle direction, not by assuming
    # a numerical cutoff. Start with n=1 and the smallest allowed trace, 3.
    # One failed power trace refutes the conjunction without testing any sigma.
    last = 2
    status, witness = "none_found", None
    note = "No absolute trace-integrality obstruction was found in the completed range."

    # M=rho(T)=rho(S)rho(R) has det(M)=-1 and trace h=(omega^2-omega)/2.
    # For f_m=tr(M^m rho(S)), Cayley-Hamilton gives f_m=h*f_{m-1}+f_{m-2},
    # with f_0=0 and f_1=tr(rho(R))=-1. Store f_m=q_m for odd m and
    # f_m=h*q_m for even m, so the recurrence needs only rational numbers.
    h_squared = Q(-3, 4)
    previous, current = Q(0), Q(-1)
    try:
        for m in range(2, 513):
            check_time()
            odd = m % 2
            previous, current = current, previous + (h_squared if odd else 1) * current
            if m == 2:
                continue  # Recurrence seed only: parabolic, not a test case.

            # f_m^2 is rational, so f_m is integral over Z iff f_m^2 is in Z.
            # Failure rules out integrality for every choice of roots in K_gamma.
            square = current * current * (1 if odd else h_squared)
            if square.denominator != 1:
                witness = verify(m, square)
                status = "counterexample"
                note = (f"The directly verified trace {witness['trace']} has noninteger "
                        f"rational square {square}, ruling out algebraic integrality in any field.")
                last = m
                break
            last = m
    except TimeoutError:
        note = "The wall-time guard stopped the search before another case was completed."
    except ArithmeticError as exc:
        status, witness, note = "error", None, f"Exact verification failed: {exc}."

    span = f"every integer 3 <= m <= {last}" if last >= 3 else "no completed values of m"
    return {
        "status": status,
        "checked": (f"Absolute trace integrality for {span}, gamma=T^m S, n=1, "
                    "tau_star=(m+sqrt(m^2-4))/2, for the constant representation "
                    "rho(S)=swap, rho(ST)=P diag(omega,omega^2) P^-1, "
                    "P=((1,1/2),(0,1)), omega=(-1+i*sqrt(3))/2."),
        "witness": witness,
        "note": note,
    }


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
