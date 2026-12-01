```python
import json
import time
from itertools import chain
from math import factorial, gcd

START = time.monotonic()
SEARCH_END = START + 800
VERIFY_END = START + 880
deadline = SEARCH_END


class OutOfTime(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise OutOfTime


def parameters(N):
    # Search near multiples of prime powers, where several different cycle
    # types can have large centralizers at the same prime. For example, at
    # r=79 the lengths 80, 96, 128 have the same (v_2(k)+1)/k. Repeating
    # any one of them m times costs only the binary digit sum of m relative
    # to this common linear bound on v_2(k^m m!).
    qs = {}
    for p in (2, 3, 5, 7):
        q = p
        while q <= N:
            tick()
            for a in range(1, 9):
                for r in (a*q - 1, a*q):
                    if 4 <= r <= N - 2:
                        qs.setdefault(r, set()).add(q)
            q *= p
    return qs


def insert_length(j, N, old_L, old_U):
    # For allowed lengths >= j, L[t] is the lcm of all cycle centralizers
    # z = product k^m_k m_k!, and U[t] = sum L[t]/z. L=0 means unreachable.
    L, U = old_L.copy(), old_U.copy()
    z = 1
    for m in range(1, N // j + 1):
        tick()
        used = m*j
        z *= used
        for t in chain((0,), range(j + 1, N - used + 1)):
            if not (t & 63):
                tick()
            i = used + t
            den = z * old_L[t]
            prev = L[i]
            if not prev:
                L[i], U[i] = den, old_U[t]
            else:
                d = gcd(prev, den)
                mult = den // d
                L[i] = prev * mult
                U[i] = U[i] * mult + old_U[t] * (prev // d)
    return L, U


def single_gcd(r, n, L, U):
    # All counts here are divided by n!/L[n]. Length n-1 cannot occur;
    # forbidding n removes exactly the one-cycle term.
    h = gcd(U[n], L[n] // n)
    for k in range(r + 1, n - r):
        tick()
        if h == 1:
            break
        # Removing the k-cycle exponential factor multiplies the EGF by
        # exp(-x^k/k). The denominator below divides L[n]: appending m
        # k-cycles to any residual type introduces an integer binomial
        # factor in its centralizer in addition to k^m m!.
        z, delta = 1, 0
        for m in range(1, n // k + 1):
            if not (m & 31):
                tick()
            z *= m*k
            t = n - m*k
            if L[t]:
                v = U[t] * (L[n] // (z * L[t]))
                delta += v if m & 1 else -v
        h = gcd(h, delta)
    return h


def exceptional_supports(rows, first, left, prefix_z, parts, limit):
    # A type can matter modulo the normalized singleton gcd h only if
    # its centralizer does not divide limit=L[n]/h. An entire suffix can
    # often be discarded by one exact lcm divisibility test.
    tick()
    if left < first or limit % (prefix_z * rows[first][left]) == 0:
        return
    if limit % (prefix_z * left):
        yield parts + (left,)
    for j in range(first, left // 2 + 1):
        tick()
        if limit % (prefix_z * rows[j][left]) == 0:
            break
        z = prefix_z
        for m in range(1, left // j + 1):
            if not (m & 31):
                tick()
            z *= j*m
            t = left - m*j
            if t > j:
                yield from exceptional_supports(
                    rows, j + 1, t, z, parts + (j,), limit)
            elif t == 0 and limit % z:
                yield parts + (j,)


def restricted(allowed, n, L, h):
    # Evaluate the Boolean assignment allowing precisely these lengths.
    # Return its normalized count modulo h, including all multiplicities.
    divs = []
    d = 0
    for k in allowed:
        d = gcd(d, k)
        divs.append(d)

    def visit(i, t, z):
        tick()
        if not t:
            return (L // z) % h
        if t % divs[i]:
            return 0
        k = allowed[i]
        if i == 0:
            m = t // k
            return (L // (z * k**m * factorial(m))) % h
        total = 0
        for m in range(t // k + 1):
            tick()
            total += visit(i - 1, t - m*k, z)
            z *= (m + 1)*k
        return total % h

    return visit(len(allowed) - 1, n, 1)


def compare(r, n, rows, U):
    L = rows[r + 1]
    h = single_gcd(r, n, L, U)
    if h != 1:
        seen = set()
        for T in exceptional_supports(rows, r + 1, n, 1, (), L[n] // h):
            tick()
            if T in seen:
                continue
            if restricted(T, n, L[n], h):
                return h, T
            if len(seen) == 32768:
                seen.clear()
            seen.add(T)
    # Completeness: group the normalized class sizes by exact support.
    # If any group is nonzero modulo h, take an inclusion-minimal such
    # support T. Allowing T then gives a nonzero count modulo h, and at
    # least one type in that group must have been exceptional.
    return h, None


def direct(n, r, *, omit=None, allow=None):
    # Independent labeled count: expose the cycle containing label 1.
    # Scaling the count at m by n!/m! changes the recurrence to
    # m*H[m] = sum H[m-k] over allowed k. At m=n there is no scaling.
    H = [factorial(n)] + [0]*n
    prefix = 0
    for m in range(1, n + 1):
        tick()
        if allow is None:
            if m > r:
                prefix += H[m-r-1]
            v = prefix
            if omit is not None and m >= omit:
                v -= H[m-omit]
        else:
            v = 0
            for k in allow:
                if k > m:
                    break
                v += H[m-k]
        H[m], rem = divmod(v, m)
        if rem:
            raise ArithmeticError("nonintegral labeled recurrence")
    return H[n]


def direct_G(r, n):
    G = 0
    for k in range(r + 1, n + 1):
        tick()
        G = gcd(G, direct(n, r, omit=k))
    return G


def small_check(r, n, L, U, h, T):
    scale = factorial(n) // L
    G = direct_G(r, n)
    if scale*U != direct(n, r) or scale*h != G:
        raise ArithmeticError("small-member count or singleton gcd disagrees")
    g = 0
    for mask in range(1 << (n-r)):
        tick()
        A = tuple(k for k in range(r+1, n+1) if mask >> (k-r-1) & 1)
        g = gcd(g, direct(n, r, allow=A))
    if (g != G) != (T is not None):
        raise ArithmeticError("exhaustive small-member gcd disagrees")


def band(lo, N, record):
    global deadline
    qs = parameters(N)
    rows = [None]*(N + 2)
    U = [1] + [0]*N
    rows[N + 1] = U
    for j in range(N, 4, -1):
        tick()
        L, U = insert_length(j, N, rows[j + 1], U)
        rows[j] = L
        r = j - 1
        if r not in qs:
            continue
        low = max(lo + 1, r + 2, 3*j if N > 16 else 0)
        for n in range(low, N + 1):
            tick()
            if not any(n % q in (0, 1, q-1) for q in qs[r]):
                continue
            h, T = compare(r, n, rows, U)
            if (r, n) in ((4, 6), (4, 10), (4, 16)):
                small_check(r, n, L[n], U[n], h, T)
            if T is not None:
                deadline = VERIFY_END
                if not (4 <= r <= n - 2 and all(r < k <= n for k in T)):
                    raise ArithmeticError("witness outside the domain")
                G = direct_G(r, n)
                count = direct(n, r, allow=T)
                scale = factorial(n) // L[n]
                if (G != scale*h or count % G == 0 or
                        count % G != scale*restricted(T, n, L[n], h)):
                    raise ArithmeticError("independent witness verification failed")
                witness = {"r": r, "n": n, "allowed_cycle_lengths": T,
                           "G_hex": hex(G), "count_mod_G_hex": hex(count % G)}
            else:
                witness = None
            record["pairs"] += 1
            record["last"] = (r, n)
            if witness is not None:
                return witness
    return None


def main():
    global deadline
    records = []
    status, witness = "none_found", None
    note = "The two gcds agree for every completed pair."
    lo = 0
    try:
        for N, seconds in ((16, 20), (256, 45), (512, 80),
                           (1024, 175), (2048, 800)):
            if time.monotonic() >= SEARCH_END:
                break
            deadline = min(SEARCH_END, time.monotonic() + seconds)
            rec = {"band": [lo, N], "pairs": 0, "last": None}
            records.append(rec)
            try:
                witness = band(lo, N, rec)
            except OutOfTime:
                if deadline == VERIFY_END:
                    status = "error"
                    note = "Independent verification did not finish before its deadline."
                    break
            if witness is not None:
                status = "counterexample"
                note = "The verified singleton gcd does not divide the count allowing precisely the listed lengths."
                break
            lo = N
    except Exception as exc:
        status, witness = "error", None
        note = f"Search failed with {type(exc).__name__}: {exc}."

    checked = (
        "Each band (lo,N] covers its indicated prefix, sorted by decreasing r "
        "then increasing n, of distinct pairs with lo<n<=N, r>=4, n>=r+2, "
        "r=a*q-1 or a*q for 1<=a<=8 and q a positive power of 2,3,5,7 "
        "(prime base), and n congruent to 0,1 or -1 modulo that same q; "
        "bands with N>16 also require n>=3*(r+1). "
        "Each completed pair compares the full gcds, not just their prime supports. "
        "Prefix lengths and last inclusive (r,n): " + json.dumps(records)
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
