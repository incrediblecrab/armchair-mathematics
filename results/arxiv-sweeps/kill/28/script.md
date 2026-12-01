```python
import time

DEADLINE = time.monotonic() + 875

import json
from functools import lru_cache
from itertools import product
from math import prod

MAX_VOLUME = 256


class TimeUp(Exception):
    pass


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


def vertices(d):
    return list(product(*(range(1, s + 1) for s in d)))


def dist(p, q):
    return abs(p[0] - q[0]) + abs(p[1] - q[1]) + abs(p[2] - q[2])


def target(d):
    n = prod(d)
    k = sum(s % 2 == 0 for s in d)
    return sum((n // s) * (s * s // 2) for s in d) - k - ((1 << (k - 1)) - 1)


def path_length(d, path):
    if len(path) != prod(d) or set(path) != set(vertices(d)):
        raise ArithmeticError("candidate is not an ordering of the box")
    return sum(dist(p, q) for p, q in zip(path, path[1:]))


# Let R(v) be twice the L1 distance to the box center, and let
# e(u,v) = R(u) + R(v) - 2*dist(u,v) >= 0. Every path has
# 2*length = 2*sum(R) - R(first) - R(last) - sum(e).
# Summing on each axis gives sum(R) = sum((N//s)*(s*s//2) for s in d).
# On the even axes, group sign strings into complementary pairs. All
# 2**(k-1) classes occur. An edge changing class agrees in sign on at
# least one even axis, contributing at least 2 to e. Each endpoint has
# R >= k. Thus target(d) is an upper bound, and attaining it requires
# central endpoints and an edge-loss budget of exactly 2*(2**(k-1)-1).
def tight_path(d):
    v = vertices(d)
    n = len(v)
    k = sum(s % 2 == 0 for s in d)
    r = [sum(abs(2 * x - s - 1) for x, s in zip(p, d)) for p in v]
    centers = sum(1 << i for i in range(n) if r[i] == k)
    edges = [sorted((r[i] + r[j] - 2 * dist(p, q), j)
                    for j, q in enumerate(v) if i != j)
             for i, p in enumerate(v)]

    @lru_cache(maxsize=65536)
    def suffix(i, unused, budget):
        check_time()
        if not unused:
            return (i,) if r[i] == k else None
        if not (unused & centers):
            return None
        for loss, j in edges[i]:
            if loss > budget:
                break
            bit = 1 << j
            if unused & bit:
                tail = suffix(j, unused ^ bit, budget - loss)
                if tail is not None:
                    return (i,) + tail
        return None

    try:
        full = (1 << n) - 1
        for i in range(n):
            if r[i] == k:
                path = suffix(i, full ^ (1 << i), 2 * ((1 << (k - 1)) - 1))
                if path is not None:
                    return [v[j] for j in path]
        return None
    finally:
        suffix.cache_clear()


def lift(d, base, seed):
    # Embed the seed centrally. Each extra reflection pair x,y increases
    # the upper bound by 2*dist(x,y); only accept splices with that gain.
    offset = tuple((s - b) // 2 for s, b in zip(d, base))
    path = [tuple(x + t for x, t in zip(p, offset)) for p in seed]
    core = set(path)
    for x in vertices(d):
        check_time()
        y = tuple(s + 1 - t for s, t in zip(d, x))
        if x >= y or x in core:
            continue
        separation = dist(x, y)
        for i, (p, q) in enumerate(zip(path, path[1:])):
            need = dist(p, q) + separation
            if dist(p, x) + dist(y, q) == need:
                pair = (x, y)
            elif dist(p, y) + dist(x, q) == need:
                pair = (y, x)
            else:
                continue
            path[i + 1:i + 1] = pair
            break
        else:
            return None  # A missed splice is not a refutation.
    return path


def direct_maximum(d):
    # Independent verifier: unrestricted subset/endpoint DP on the
    # original vertices, with no center, sign, budget, or seed assumptions.
    v = vertices(d)
    n = len(v)
    w = [[sum(abs(p[t] - q[t]) for t in range(3)) for q in v] for p in v]

    @lru_cache(maxsize=65536)
    def best(mask, end):
        check_time()
        prev = mask ^ (1 << end)
        if not prev:
            return 0, -1
        value, parent = -1, -1
        bits = prev
        while bits:
            bit = bits & -bits
            bits ^= bit
            j = bit.bit_length() - 1
            candidate = best(prev, j)[0] + w[j][end]
            if candidate > value:
                value, parent = candidate, j
        return value, parent

    try:
        mask = (1 << n) - 1
        optimum, i = max((best(mask, j)[0], j) for j in range(n))
        order = []
        while mask:
            order.append(v[i])
            j = best(mask, i)[1]
            mask ^= 1 << i
            i = j
        order.reverse()
        if path_length(d, order) != optimum:
            raise ArithmeticError("direct optimum failed reconstruction")
        return optimum, order
    finally:
        best.cache_clear()


def boxes():
    cases = []
    for a in range(2, MAX_VOLUME + 1):
        if a ** 3 > MAX_VOLUME:
            break
        for b in range(a, MAX_VOLUME + 1):
            if a * b * b > MAX_VOLUME:
                break
            for c in range(b, MAX_VOLUME // (a * b) + 1):
                n = a * b * c
                if n % 2 == 0:
                    cases.append((n, a, b, c))
    return sorted(cases)


def main():
    status, witness = "none_found", None
    note = "Every checked box attained the proved upper bound."
    count, last = 0, None
    verifying = False
    seeds = {}
    try:
        for case in boxes():
            check_time()
            d = case[1:]
            goal = target(d)
            base = tuple(2 + s % 2 for s in d)
            if base not in seeds:
                seeds[base] = tight_path(base)
            path = seeds[base]
            if d != base and path is not None:
                path = lift(d, base, path)
            length = None if path is None else path_length(d, path)
            if d != base and (length is None or length < goal):
                path = tight_path(d)
                length = None if path is None else path_length(d, path)

            if length != goal:
                verifying = True
                optimum, order = direct_maximum(d)
                if optimum == goal:
                    raise ArithmeticError("independent optimum contradicts the tight-path search")
                witness = {"box": d, "ordering": order, "M": optimum, "predicted_M": goal}
                status = "counterexample"
                note = "Unrestricted subset DP verified the optimum and reconstructed an attaining ordering."
            count += 1
            last = case
            if witness is not None:
                break
    except TimeUp:
        if verifying:
            status = "error"
            note = "Direct verification timed out, so the unfinished box is not counted."
        else:
            note = "The wall-time cutoff stopped the search before the next box was counted."
    except Exception as exc:
        status, witness = "error", None
        note = f"The search stopped with {type(exc).__name__}: {exc}."

    checked = ("0 completed boxes" if last is None else
               f"{count} boxes: all integer 2<=a<=b<=c with abc even and "
               f"(abc,a,b,c)<={last} in lexicographic order")
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
