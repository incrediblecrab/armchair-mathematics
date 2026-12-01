```python
import json
import time

# The clock is used only for the watchdog, never for a mathematical decision.
DEADLINE = time.monotonic() + 840


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def cellular_obstruction(n):
    # In the standard CW structure of RP^infinity there is one cell per
    # dimension, with integral boundary coefficient 1 + (-1)^k in degree k.
    # The inclusion of RP^n sends its top cell to that same cell. Over F2,
    # check that it is a cycle and cannot be hit by the target's next cell.
    # Its nonzero homology class cannot factor through an (n-2)-complex.
    def boundary(k):
        return (1 + (-1) ** k) % 2

    return boundary(n) == 0 and boundary(n + 1) == 0


def verify(n):
    check_time()
    # The antipodal action is free and isometric, so its quotient is closed,
    # connected and smooth, and inherits the unit sphere's scalar curvature.
    scalar = n * (n - 1)
    if n < 2 or scalar <= 0:
        raise ValueError("The simply connected sphere cover or PSC hypothesis failed.")

    # S^infinity is contractible. The inverse image of the coordinate RP^n
    # under S^infinity -> RP^infinity is exactly S^n, simply connected here.
    # Thus the coordinate inclusion classifies the actual universal cover.
    #
    # Independent check directly from that cover, without cellular boundaries:
    # radially identify S^n with the boundary of the (n+1)-cross-polytope.
    # A quotient facet has vertices +/-e_i ordered by i; choose its unique
    # lift starting at +e_0. The sum of quotient facets is an F2 cycle:
    # each ridge omits one axis and has exactly two extensions, one per sign.
    #
    # Choose +e_i as the preferred lift of each vertex. The sheet change on
    # an edge is the XOR of its sign bits, a cocycle representing u^*x for
    # the universal double-cover class x. The Alexander-Whitney definition
    # of its n-th cup power multiplies these changes along consecutive edges.
    pairing = 0
    for mask in range(1 << n):  # Stream one facet at a time.
        check_time()
        previous, product = 0, 1
        for i in range(n):
            check_time()
            sign = (mask >> i) & 1
            product &= previous ^ sign
            previous = sign
        pairing ^= product

    if pairing != 1:
        raise ValueError("Independent evaluation on the quotient facet cycle failed.")

    # Any map into the specified skeleton pulls x^n back to zero since the
    # skeleton has dimension < n; homotopic maps have identical pullbacks.
    return {
        "n": n,
        "M": "Unit S^n in R^(n+1) modulo v ~ -v",
        "metric": "unit round quotient metric",
        "scalar_curvature": scalar,
        "pi": "C2 acting by the antipodal involution on S^n",
        "Bpi": "RP^infinity with its standard one-cell-per-dimension CW structure",
        "u": "[v] -> [(v,0,...)]",
        "required_skeleton_dimension": n - 2,
        "certificate": {
            "class": "(u^*x)^n over F2, with x the universal double-cover class",
            "cycle": "sum of all antipodal facet pairs of the cross-polytope boundary",
            "pairing": pairing,
        },
    }


def search():
    last = 1

    def result(status, note, witness=None):
        dims = "no completed dimensions" if last < 2 else f"all integers 2 <= n <= {last}"
        return {
            "status": status,
            "checked": "Round RP^n with coordinate inclusion into standard RP^infinity: " + dims,
            "witness": witness,
            "note": note,
        }

    try:
        # Strict reading: the assertion is about M itself, with no spin,
        # orientability, n >= 5, or torsion-free hypothesis. Start at RP^2:
        # lower-dimensional round projective spaces do not have positive
        # scalar curvature. Include the suggested RP^7 if not stopped earlier.
        for n in range(2, 8):
            check_time()
            if cellular_obstruction(n):
                witness = verify(n)
                last = n
                return result(
                    "counterexample",
                    "The nonzero top cup power rules out a homotopy into the required skeleton.",
                    witness,
                )
            last = n
    except TimeoutError:
        return result("none_found", "The watchdog stopped the search before a witness was verified.")
    except ValueError as exc:
        return result("error", str(exc))

    return result("none_found", "The cellular test detected no obstruction in the checked range.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
