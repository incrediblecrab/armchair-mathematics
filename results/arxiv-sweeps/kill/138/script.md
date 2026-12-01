```python
import time

START = time.monotonic()
SEARCH_END = START + 875
VERIFY_END = START + 890

import json
from collections import namedtuple
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product


class Deadline(Exception):
    pass


def tick(end=SEARCH_END):
    if time.monotonic() >= end:
        raise Deadline


Cell = namedtuple("Cell", "down blockers arm links span")


def layout(mu):
    n = len(mu)
    index = {(i, 0): i for i in range(n)}
    cells = []
    prefixes, work = 1, 0
    for j in range(1, max(mu) + 1):
        tick()
        for i, height in enumerate(mu):
            if height < j:
                continue
            left = [k for k in range(i) if mu[k] >= j]
            right = [k for k in range(i + 1, n) if mu[k] >= j - 1]
            blockers = ([index[k, j] for k in left]
                        + [index[k, j - 1] for k in right])
            arm = ([index[k, j] for k in left if mu[k] <= height]
                   + [index[k, j - 1] for k in right if mu[k] < height])

            links = []
            for k in range(i - 1, -1, -1):
                if mu[k] == height:
                    links.append((index[k, j], index[k, j - 1]))
                elif mu[k] >= j - 1:
                    # Strict gap condition: even a zero-height column blocks at j=1.
                    break

            index[i, j] = n + len(cells)
            cells.append(Cell(index[i, j - 1], blockers, arm, links, height - j + 1))
            # The blockers have distinct values: every left blocker attacks
            # every right blocker, and blockers within either row are distinct.
            prefixes *= n - len(blockers)
            work += prefixes
    return cells, work


def ordered_shapes():
    # Re-scan for the next cost level instead of storing a sorted shape catalogue.
    level = 0
    while True:
        tick()
        next_level = None
        for n in range(1, 5):
            for mu in product(range(4), repeat=n):
                tick()
                if sum(mu) > 9:
                    continue
                cells, work = layout(mu)
                if not any(c.links for c in cells):
                    continue  # Both definitions are then identical term by term.
                if work == level:
                    yield work, mu, cells
                elif work > level and (next_level is None or work < next_level):
                    next_level = work
        if next_level is None:
            return
        level = next_level


@lru_cache(maxsize=256)
def changed_factor(s, rise, length, count):
    # Clear 2^s * 3^(length+1) from the defining fraction at q=1/2,t=1/3.
    return Fraction(2 * (1 if rise else 2**s) * 3**(length - count),
                    2**s * 3**(length + 1) - 1)


def factor(s, a, d, arm):
    count = sum(a < b < d or b < d < a or d < a < b for b in arm)
    return changed_factor(s, a > d, len(arm), count)


def coefficients(pi, cells):
    n = len(pi)
    values = list(pi) + [0] * len(cells)
    exponents = [0] * n
    sums = {}

    def visit(p, ordinary, restricted):
        tick()
        if p == len(cells):
            key = tuple(exponents)
            pair = sums.get(key)
            if pair is None:
                # At fixed degree <=9 and n<=4 there are at most C(12,3)=220 keys.
                if len(sums) >= 220:
                    raise ArithmeticError("coefficient support exceeded its bound")
                sums[key] = [ordinary, restricted]
            else:
                pair[0] += ordinary
                pair[1] += restricted
            return

        c = cells[p]
        d = values[c.down]
        blocked = {values[v] for v in c.blockers}
        arm = tuple(values[v] for v in c.arm)
        banned = {values[bottom] for _, bottom in c.links}
        drop = {top for top, bottom in c.links if values[top] == values[bottom]}
        # Strict reading: deletion changes BOTH C and the denominator's arm length.
        mixed_arm = tuple(values[v] for v in c.arm if v not in drop) if drop else arm

        for a in range(1, n + 1):
            tick()
            if a in blocked:
                continue
            o = ordinary
            r = 0 if a in banned else restricted
            if a != d:
                w = factor(c.span, a, d, arm)
                o *= w
                if r:
                    r *= w if mixed_arm is arm else factor(c.span, a, d, mixed_arm)
            values[n + p] = a
            exponents[a - 1] += 1
            visit(p + 1, o, r)
            exponents[a - 1] -= 1

    visit(0, 1, 1)
    return sums


def verify(mu, pi, exponents):
    # Independent enumeration: assign the target multiset column by column,
    # then test completed fillings by the literal definitions.
    tick(VERIFY_END)
    n = len(mu)
    if (n < 1 or any(type(h) is not int or h < 0 for h in mu)
            or any(type(a) is not int for a in pi)
            or sorted(pi) != list(range(1, n + 1))
            or len(exponents) != n or sum(exponents) != sum(mu)
            or any(type(e) is not int or e < 0 for e in exponents)):
        raise ValueError("candidate outside the stated domain")

    q, t = Fraction(1, 2), Fraction(1, 3)
    boxes = [(i, j) for i in range(n) for j in range(1, mu[i] + 1)]
    f = {(i, 0): pi[i] for i in range(n)}
    sites = list(f) + boxes
    remaining = list(exponents)
    totals = [Fraction(0), Fraction(0)]

    def term(mixed):
        weight = Fraction(1)
        for i, j in boxes:
            tick(VERIFY_END)
            a, d = f[i, j], f[i, j - 1]
            H = set()
            if mixed:
                for k in range(i):
                    if mu[k] == mu[i] and all(
                        mu[h] == mu[i] or mu[h] < j - 1 for h in range(k + 1, i)
                    ):
                        H.add(k)
                        if a == f[k, j - 1]:
                            return 0
            if a == d:
                continue

            entries = []
            for k in range(n):
                if k < i and j <= mu[k] <= mu[i]:
                    if k not in H or f[k, j] != f[k, j - 1]:
                        entries.append(f[k, j])
                elif k > i and j - 1 <= mu[k] < mu[i]:
                    entries.append(f[k, j - 1])
            if a < d:
                count = sum(a < b < d for b in entries)
            else:
                count = sum(b < d or a < b for b in entries)
            s = mu[i] - j + 1
            weight *= ((q**s if a > d else 1) * t**count * (1 - t)
                       / (1 - q**s * t**(len(entries) + 1)))
        return weight

    def assign(p):
        tick(VERIFY_END)
        if p == len(boxes):
            for i, j in sites:
                tick(VERIFY_END)
                for k, row in sites:
                    if ((row == j and k < i) or (row == j - 1 and k > i)):
                        if f[i, j] == f[k, row]:
                            return
            totals[0] += term(False)
            totals[1] += term(True)
            return
        for v in range(n):
            tick(VERIFY_END)
            if remaining[v]:
                remaining[v] -= 1
                f[boxes[p]] = v + 1
                assign(p + 1)
                remaining[v] += 1

    assign(0)
    return tuple(totals)


def search():
    completed, last, verifying = 0, None, False

    def report(status, note, witness=None):
        checked = (
            f"At q=1/2,t=1/3, all x-coefficients for the first {completed} cases "
            "with 1<=n<=4, 0<=mu_i<=3, sum(mu)<=9, some nonempty H, and pi any "
            "permutation of 1..n, ordered increasingly by (work,n,mu,pi), where "
            "work counts nonempty ordinary filling prefixes in bottom-up, "
            f"left-to-right order; last inclusive key={last!r}; partial cases excluded."
        )
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        for work, mu, cells in ordered_shapes():
            n = len(mu)
            for pi in permutations(range(1, n + 1)):
                tick()
                bad = None
                for exp, (o, r) in coefficients(pi, cells).items():
                    tick()
                    if o != r and bad is None:
                        bad = exp, o, r
                completed += 1
                last = work, n, mu, pi
                if bad is not None:
                    verifying = True
                    exp, o, r = bad
                    vo, vr = verify(mu, pi, exp)
                    if vo == vr or (vo, vr) != (o, r):
                        raise ArithmeticError("independent coefficient verification disagreed")
                    witness = dict(n=n, mu=mu, pi=pi, x_exponents=exp,
                                   q="1/2", t="1/3", ordinary_coefficient=str(vo),
                                   restricted_coefficient=str(vr))
                    return report("counterexample", "The independently computed coefficients differ at a specialization with nonzero denominators.", witness)
        return report("none_found", "All coefficients agreed at this specialization, which does not prove the indeterminate identity.")
    except Deadline:
        if verifying:
            return report("error", "Independent verification timed out, so no witness is reported.")
        return report("none_found", "The search reached its time cutoff without a discrepancy in the completed prefix.")
    except Exception as exc:
        return report("error", f"Computation stopped on {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
