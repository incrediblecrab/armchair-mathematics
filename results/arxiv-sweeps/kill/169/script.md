```python
#!/usr/bin/env python3
import itertools
import json
import time

DEADLINE = time.monotonic() + 870


class TimeUp(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


# Strict reading: actual matrix groups, not projective quotients; no
# non-elementarity restriction. The generating reflections must be pairwise
# distinct, the inequalities are non-strict, and trace 3 needs no cosine test.
#
# Put u = exp(2*pi*i/p), n_k = (1,u^k,0), and S_k = R(n_k). These are the
# suggested real normals in a unitary basis: (x,y) -> (x-iy,x+iy)/sqrt(2),
# followed by a nonzero rescaling of each normal.
def index_search(p, counts):
    def distance(k):
        return min(k % p, (-k) % p)

    # S_i S_j = diag(u^(j-i),u^(i-j),1). The group consists of p rotations
    # and the p matrices S_k. Since p is an odd prime, no nonidentity rotation
    # is an involution, and any two distinct S_k generate the whole group.
    for a, b, c in itertools.permutations(range(p), 3):
        poll()
        # S_c S_b S_c = S_(2c-b). A distance d represents trace
        # 1+2*cos(2*pi*d/p), strictly decreasing for 0 <= d <= p/2.
        w, x, y, z = (distance(b - c), distance(a - c),
                      distance(a - b), distance(a - (2*c - b)))
        # For d>0, injectivity of cos on [0,pi] forces q=p/d.
        good = (w >= x >= y >= z
                and all(d == 0 or p % d == 0 for d in (w, x, y, z)))
        counts["index_good"] += int(good)
        counts["index"] += 1


def matrix_verify(p, counts):
    # Independent verifier: construct R(n) from its definition and work with
    # full 3x3 matrices over Z[u]. Since p is prime, Phi_p = 1+X+...+X^(p-1).
    def reduce(v):
        return tuple(t - v[-1] for t in v[:-1])

    def root(k):
        v = [0] * p
        v[k % p] = 1
        return reduce(v)

    zero = (0,) * (p - 1)
    one = root(0)
    minus_one = tuple(-t for t in one)

    def add(*vs):
        return tuple(map(sum, zip(*vs)))

    def mul(a, b):
        if a == zero or b == zero:
            return zero
        if a == one:
            return b
        if b == one:
            return a
        v = [0] * p
        for i, t in enumerate(a):  # Both polynomial degrees are at most 9.
            if t:
                for j, s in enumerate(b):
                    v[(i + j) % p] += t * s
        return reduce(v)

    def dot(a, b):
        return add(*(mul(t, s) for t, s in zip(a, b)))

    def mm(a, b):
        poll()
        cols = tuple(zip(*b))
        return tuple(tuple(dot(row, col) for col in cols) for row in a)

    def trace(a):
        return add(a[0][0], a[1][1], a[2][2])

    identity = tuple(tuple(one if i == j else zero for j in range(3))
                     for i in range(3))

    def reflection(k):
        n = (one, root(k), zero)
        dual = (one, root(-k), zero)  # n*H for H = diag(1,1,-1)
        if dot(dual, n) != add(one, one):
            raise ArithmeticError("normal did not have positive norm 2")
        # The factor 2/(n*Hn) is exactly 1.
        return tuple(tuple(add(mul(n[i], dual[j]),
                               minus_one if i == j else zero)
                           for j in range(3)) for i in range(3))

    def closure(gens):
        seen = {identity}
        pending = [identity]
        while pending:
            poll()
            a = pending.pop()
            for b in gens:
                v = mm(a, b)
                if v not in seen:
                    if len(seen) >= 2*p:
                        raise ArithmeticError("group exceeded its dihedral bound")
                    seen.add(v)
                    pending.append(v)
        return seen

    refs = tuple(reflection(k) for k in range(p))
    group = closure(refs[:3])
    involutions = {a for a in group if a != identity and mm(a, a) == identity}
    # Every positive-normal reflection is a nonidentity involution. Equality
    # here proves that none were missed, without assuming the index model.
    if len(group) != 2*p or len(set(refs)) != p or involutions != set(refs):
        raise ArithmeticError("matrix group or reflection classification disagreed")

    # Exact ordering of real field elements by decreasing cosine on [0,pi].
    rank = {add(one, root(k), root(-k)): k for k in range(p//2 + 1)}
    three = add(one, one, one)
    # If t=1+u^k+u^(-k) equals 1+2*cos(2*pi/q), a primitive q-th root
    # solves X^2-(t-1)X+1=0. Its roots are u^k,u^(-k), so q must divide p.
    allowed = {add(one, root(p//q), root(-(p//q)))
               for q in range(2, p + 1) if p % q == 0}

    for a, b, c in itertools.permutations(refs, 3):
        poll()
        generates = closure((a, b, c)) == group
        bc, ac = mm(b, c), mm(a, c)
        values = (trace(bc), trace(ac), trace(mm(a, b)), trace(mm(ac, bc)))
        if any(t not in rank for t in values):
            raise ArithmeticError("matrix trace outside the certified real ordering")
        w, x, y, z = (rank[t] for t in values)
        good = (generates and w >= x >= y >= z
                and all(t == three or t in allowed for t in values))
        counts["generating"] += int(generates)
        counts["matrix_good"] += int(good)
        counts["matrix"] += 1
    return len(group)


def search(records):
    for p in (5, 7, 11):
        poll()
        r = dict(p=p, total=p*(p-1)*(p-2), index=0, index_good=0,
                 matrix=0, generating=0, matrix_good=0)
        records.append(r)
        index_search(p, r)
        if r["index_good"]:
            continue
        order = matrix_verify(p, r)
        if not (r["index"] == r["matrix"] == r["generating"] == r["total"]
                and r["matrix_good"] == 0):
            raise ArithmeticError("independent ordered-triple enumeration disagreed")
        return {
            "p": p,
            "u": f"exp(2*pi*i/{p})",
            "H_diagonal": [1, 1, -1],
            "generator_normals": [[1, 1, 0], [1, "u", 0], [1, "u^2", 0]],
            "group_order": order,
            "reflection_count": p,
            "ordered_generating_triples": r["generating"],
            "good_generating_triples": r["matrix_good"],
        }
    return None


def main():
    records = []
    witness = None
    status = "none_found"
    try:
        witness = search(records)
        if witness is None:
            note = "Every screened group admitted a good generating triple."
        else:
            status = "counterexample"
            note = "This group fixes the negative coordinate line and has no good generating triple."
    except TimeUp:
        note = "The wall-time guard stopped the search without a verified counterexample."
    except Exception as exc:
        status = "error"
        note = f"Computation failed with {type(exc).__name__}: {exc}."

    coverage = "; ".join(
        f"p={r['p']}: index {r['index']}/{r['total']} ({r['index_good']} good), "
        f"matrix {r['matrix']}/{r['total']} ({r['generating']} generating, "
        f"{r['matrix_good']} good)" for r in records)
    checked = ("Groups generated by R(n_0),R(n_1),R(n_2) with "
               "n_k=(1,exp(2*pi*i*k/p),0); completed lexicographic prefixes of "
               "ordered distinct triples of indices in [0,p): " + (coverage or "empty"))
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note)))


if __name__ == "__main__":
    main()
```
