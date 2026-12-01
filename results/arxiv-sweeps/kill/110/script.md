```python
import time
import json

DEADLINE = time.monotonic() + 850


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def first_matrix(progress):
    # On the six unit vectors in dimension six, a frequency row evaluates
    # to precisely its six entries as exponents. Thus this is a spectrum
    # search in the next ternary dimension, not just padding a known set.
    #
    # Subtract a common frequency to clear row zero, then a constant from
    # each row to clear column zero (a fixed phase on the unit vectors).
    # Permute the last five columns to normalize the second row, which is
    # then the least possible balanced row. Sort the remaining rows.
    def visit(rows, start):
        check_time()
        if len(rows) == 6:
            progress["full"] += 1
            return rows

        for code in range(start, 3**5):
            check_time()
            row = (0,) + tuple((code // w) % 3 for w in (81, 27, 9, 3, 1))
            compatible = True
            for old in rows:
                check_time()
                counts = [0, 0, 0]
                for a, b in zip(row, old):
                    counts[(a - b) % 3] += 1
                if counts != [2, 2, 2]:
                    compatible = False
                    break
            progress["trials"] += 1
            if compatible:
                result = visit(rows + (row,), code + 1)
                if result is not None:
                    return result
        return None

    return visit(((0,) * 6, (0, 0, 1, 1, 2, 2)), int("01122", 3) + 1)


def units(d):
    return tuple(tuple(int(i == j) for j in range(d)) for i in range(d))


def verify(w):
    # Independent of the matrix search: use only the explicit group,
    # points and frequencies. Read "subset" literally: no spanning
    # condition, nor any divisibility hypothesis on |E|, is imposed.
    check_time()
    p, d, points, spectrum = w["p"], w["d"], w["E"], w["spectrum"]
    if type(p) is not int or p != 3 or type(d) is not int or d < 1:
        raise ValueError("not a positive-dimensional ternary vector space")
    if not points or len(points) != len(spectrum):
        raise ValueError("empty point set or incorrect spectrum size")

    for name, vectors in (("point", points), ("frequency", spectrum)):
        seen = set()
        for v in vectors:
            check_time()
            if len(v) != d or any(type(c) is not int or not 0 <= c < p for c in v):
                raise ValueError(f"invalid {name} vector")
            if v in seen:
                raise ValueError(f"duplicate {name} vector")
            seen.add(v)

    # In Z[z]/(z²+z+1), use the basis 1,z for a primitive cube root z.
    # Distinct frequency vectors give distinct characters on the full group.
    for i, a in enumerate(spectrum):
        check_time()
        for j in range(i):
            check_time()
            b = spectrum[j]
            const = linear = 0
            for x in points:
                check_time()
                k = sum((u - v) * t for u, v, t in zip(a, b, x)) % p
                if k == 0:
                    const += 1
                elif k == 1:
                    linear += 1
                else:
                    const -= 1
                    linear -= 1
            if const or linear:
                raise ValueError(f"nonzero character inner product for rows {j} and {i}")

    # A bijection E x T -> G forces |E|*|T| = |G| for an integer |T|.
    # Divisibility would be inconclusive, not proof of tiling.
    if (p**d) % len(points) == 0:
        raise ValueError("cardinality does not exclude a tiling")


def main():
    progress = {"trials": 0, "full": 0}
    control_ok = target_ok = 0
    witness = None
    try:
        # For |E| > 1, one orthogonal pair already requires equal counts
        # of all three phases. Six is the smallest such size not dividing
        # a ternary group order. One DFS serves both dimensions.
        matrix = first_matrix(progress)
        if matrix is None:
            status = "none_found"
            note = "The normalized matrix search was exhausted without a witness."
        else:
            control = {
                "p": 3, "d": 5, "E": tuple(zip(*matrix[1:])),
                "spectrum": ((0,) * 5,) + units(5),
            }
            verify(control)
            control_ok = 1
            witness = control

            target = {"p": 3, "d": 6, "E": units(6), "spectrum": matrix}
            verify(target)
            target_ok = 1
            witness = dict(target, control_d5=control)
            status = "counterexample"
            note = "The six unit vectors have six pairwise orthogonal characters but cannot tile because 6 does not divide 729."
    except TimeoutError:
        if witness is None:
            status = "none_found"
            note = "The time budget ended before any witness was certified."
        else:
            status = "counterexample"
            note = "The dimension-five control was certified before the time budget ended."
    except ValueError as exc:
        status, witness, note = "error", None, f"Certificate check failed: {exc}."

    checked = (
        "p=3, |E|=6: dephased 6x6 matrices starting with rows 000000,001122; "
        "append zero-initial rows in strictly increasing five-trit tail order, "
        "pruning each extension unless every new row difference has counts (2,2,2); "
        f"first {progress['trials']} row-extension tests in lexicographic DFS order completed, "
        f"{progress['full']} complete balanced matrices reached; "
        f"d=5 column certificates verified: {control_ok}; "
        f"d=6 unit-vector-set certificates verified: {target_ok}"
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
