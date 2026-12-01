```python
import sys
import time

DEADLINE = time.monotonic() + 840
sys.dont_write_bytecode = True

import json


def poll():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


# Row i is the i-place right shift. Read "always" strictly: equality must
# hold for each admissible root, and a lighter logical in either sector
# refutes it. Row spans are modules over Z/q, not binary vector spaces.
def extend(q, a, seed, size):
    v = list(seed)
    for i in range(size - 3):
        v.append((v[i] + a * v[i + 1] + (a - 1) * v[i + 2]) % q)
    return v


def distance7(q, a):
    best = None
    for seed in range(1, q**3):
        poll()
        hi, z = divmod(seed, q)
        x, y = divmod(hi, q)
        v = extend(q, a, (x, y, z), 10)
        # Three initial entries force all others; closure tests the wrap rows.
        if v[7:] == v[:3]:
            w = sum(min(t, q - t) for t in v[:7])
            if best is None or w < best:
                best = w
    if best is None:
        raise ValueError("the length-seven kernel has no nonzero word")
    return best


def diagonal_trial(q, L, a, dq, sector):
    # In row-major matrix form H_X(P,Q) = VP + QV, while
    # H_Z(P,Q) = -PV^T + V^TQ. Thus (I,-I) and (I,I), respectively,
    # have zero syndrome for every V, at Lee cost only 2L.
    bound = (L // 7) * dq
    if 2 * L >= bound:
        return None

    eye = [int(i == j) for i in range(L) for j in range(L)]
    sign = -1 if sector == "X" else 1
    u = eye + [(sign * x) % q for x in eye]

    y = extend(q, a, (1, 0, 0), L + 3)
    if y[L:] != [1, 0, 0]:
        raise ValueError("the proposed pairing word does not close")
    # Put y in the first row (X trial) or first column (Z trial) of
    # the generator's first block. Its pairing with the diagonal is y[0].
    if sector == "X":
        g = y[:L] + [0] * (2 * L * L - L)
    else:
        g = [y[i] if j == 0 else 0 for i in range(L) for j in range(L)]
        g += [0] * (L * L)

    return dict(q=q, L=L, **{"lambda": a}, sector=sector, d_q=dq,
                string_bound=bound, vector=u, weight=2 * L, generator=g,
                pairing=sum(x * t for x, t in zip(u, g)) % q)


def literal_V(n, q, a):
    first = [1, a, (a - 1) % q, q - 1] + [0] * (n - 4)
    return [[first[(j - i) % n] for j in range(n)] for i in range(n)]


def direct_lee(v, q):
    return sum(t if 2 * t <= q else q - t for t in v)


def verify_distance7(q, a):
    V = literal_V(7, q, a)
    best = word = None
    # Independent of the forward recurrence: enumerate the LAST triple.
    # Rows 0..3 have diagonal 1 and no entries left of their diagonal,
    # so backward substitution gives every possible kernel word.
    for suffix in range(q**3):
        poll()
        u = [0] * 4 + [suffix % q, (suffix // q) % q, suffix // (q * q)]
        for i in (3, 2, 1, 0):
            u[i] = -sum(V[i][j] * u[j] for j in range(i + 1, 7)) % q
        w = direct_lee(u, q)
        if w == 0 or (best is not None and w >= best):
            continue
        if all(sum(c * t for c, t in zip(row, u)) % q == 0 for row in V):
            best, word = w, u
    return best, word


def in_literal_kernel(V, q, sector, u):
    # Evaluate each Kronecker-product row on the supplied flat vector,
    # without assuming either block is diagonal or the generator is sparse.
    n = len(V)
    b = n * n
    for i in range(n):
        for j in range(n):
            poll()
            if sector == "X":
                s = sum(V[i][k] * u[k * n + j] + V[k][j] * u[b + i * n + k]
                        for k in range(n))
            else:
                s = sum(-V[j][k] * u[i * n + k] + V[k][i] * u[b + k * n + j]
                        for k in range(n))
            if s % q:
                return False
    return True


def verify(c):
    q, L, a, sector = c["q"], c["L"], c["lambda"], c["sector"]
    if q < 2 or q & (q - 1) or L <= 0 or L % 7:
        raise ValueError("parameters outside the conjecture")
    if not 0 <= a < q or (a * a - a + 2) % q or sector not in ("X", "Z"):
        raise ValueError("invalid root or sector")

    u, g = c["vector"], c["generator"]
    for v in (u, g):
        if len(v) != 2 * L * L or any(type(t) is not int or not 0 <= t < q for t in v):
            raise ValueError("invalid vector length or residue")

    V = literal_V(L, q, a)
    opposite = "Z" if sector == "X" else "X"
    if not in_literal_kernel(V, q, sector, u):
        raise ValueError("the trial vector has nonzero syndrome")
    if not in_literal_kernel(V, q, opposite, g):
        raise ValueError("the pairing generator has nonzero opposite syndrome")
    # Every row of the opposite matrix annihilates g, hence so does its
    # full row span. This argument needs no field assumption.
    pairing = sum(u[i] * g[i] for i in range(len(u))) % q
    if pairing == 0 or pairing != c["pairing"]:
        raise ValueError("the nontriviality certificate failed")

    dq, word = verify_distance7(q, a)
    if dq is None or dq != c["d_q"]:
        raise ValueError("independent length-seven minimum disagrees")
    w, bound = direct_lee(u, q), (L // 7) * dq
    if w != c["weight"] or bound != c["string_bound"] or not 0 < w < bound:
        raise ValueError("the verified weights do not give a strict refutation")
    c["minimizer_7"] = word


def search(done):
    # The q^3 kernel sweep dominates the diagonal trials: increase q first
    # and reuse each minimum across lengths, skipping the reported (4,7).
    for q, lengths in ((2, (7,)), (4, (14,)), (8, (7, 14)), (16, (7,)),
                       (32, (7,)), (64, (7,))):
        for a in range(q):
            poll()
            if (a * a - a + 2) % q:
                continue
            dq = distance7(q, a)
            for L in lengths:
                for sector in ("X", "Z"):
                    poll()
                    c = diagonal_trial(q, L, a, dq, sector)
                    done.append(f"({q},{L},{a},{sector},{dq})")
                    if c is not None:
                        verify(c)
                        return c
    return None


def main():
    done = []
    witness = None
    try:
        witness = search(done)
        if witness is None:
            status, note = "none_found", "No tested diagonal candidate refuted equality."
        else:
            status = "counterexample"
            note = "The vector has Lee weight below the string bound and its nonzero pairing excludes the opposite row span."
    except TimeoutError:
        status, note = "none_found", "The time budget ended without an independently verified witness."
    except (ValueError, ArithmeticError, MemoryError) as exc:
        status, note = "error", f"Search or verification failed ({type(exc).__name__}: {exc})."

    checked = ("Diagonal trials only, with row-major blocks X=(I,-I) in ker(H_X) "
               "and Z=(I,I) in ker(H_Z); completed (q,L,lambda,sector,exact d_q): "
               + (", ".join(done) or "none"))
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note)))


if __name__ == "__main__":
    main()
```
