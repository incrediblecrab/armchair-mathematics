```python
from collections import Counter, deque
from itertools import combinations, product


def check(ok, reason):
    if not ok:
        print("Reason:", reason)
        print("VERDICT: UNDECIDED")
        raise SystemExit


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def add(x, y, k=1):
    return tuple(a + k * b for a, b in zip(x, y))


def neg(x):
    return tuple(-a for a in x)


def exact_div(n, d):
    q, r = divmod(n, d)
    check(r == 0, f"nonintegral root pairing {n}/{d}")
    return q


# All root coordinates are doubled. Permutations of these roots are
# faithful because the roots include a basis of the ambient space.
E = tuple(tuple(2 * int(i == j) for j in range(4)) for i in range(4))
positive = (
    E
    + tuple(add(E[i], E[j], k)
            for i, j in combinations(range(4), 2) for k in (1, -1))
    + tuple((1,) + signs for signs in product((-1, 1), repeat=3))
)
roots = positive + tuple(map(neg, positive))
idx = {v: i for i, v in enumerate(roots)}
one = tuple(range(len(roots)))


def reflection(v):
    return tuple(idx[add(r, v, -exact_div(2 * dot(r, v), dot(v, v)))]
                 for r in roots)


def mul(p, q):
    return tuple(map(p.__getitem__, q))  # p after q


simple = ((1, -1, -1, -1), E[3], add(E[2], E[3], -1), add(E[1], E[2], -1))
cartan = tuple(tuple(exact_div(2 * dot(v, r), dot(v, v)) for r in simple)
               for v in simple)
print("Cartan matrix:", cartan)
check(cartan == ((2, -1, 0, 0), (-1, 2, -2, 0),
                 (0, -1, 2, -1), (0, 0, -1, 2)), "not the finite F4 Cartan matrix")

by_normal = {v: reflection(v) for v in positive}
T = tuple(by_normal[v] for v in positive)
a, b, c, d = (by_normal[v] for v in simple)


def length_table(gens):
    length = {one: 0}
    todo = deque([one])
    while todo:
        g = todo.popleft()
        for s in gens:
            h = mul(g, s)
            if h not in length:
                length[h] = length[g] + 1
                todo.append(h)
    return length


ell = length_table((a, b, c, d))
H = length_table((b, c))
# g s_v g^{-1} = s_{gv}; opposite roots label the same reflection.
lines = {g[idx[v]] % len(positive) for g in ell for v in simple}
check(lines == set(range(len(positive))) and len(set(T)) == len(positive),
      "listed reflections do not equal the conjugates of the simple reflections")
print("Weyl type: finite F4 (hence Kac-Moody); |W|, |W_J|, |T|:",
      len(ell), len(H), len(T))
check((len(ell), len(H), len(T)) == (1152, 8, 24), "construction size mismatch")

omega = tuple(idx[neg(r)] for r in roots)
w = mul(omega, mul(a, d))
x = one
gens = dict(zip("abcd", (a, b, c, d)))
for letter in "abcdcbacbdcb":
    x = mul(x, gens[letter])
images = tuple(roots[x[idx[v]]] for v in E)
print("Doubled coordinates of x(e_i):", images)
check(images == (E[2], E[3], neg(E[0]), neg(E[1])), "x word and images disagree")
u = mul(by_normal[add(E[1], E[3])], x)
z = mul(u, b)
check(all(g in ell for g in (omega, w, x, u, z)), "constructed element outside W")

adj = {g: tuple(mul(t, g) for t in T) for g in ell}


def bruhat_cone(start, step):
    # Strong Bruhat covers are exactly reflection edges of length change +1.
    seen = {start}
    todo = [start]
    while todo:
        g = todo.pop()
        for h in adj[g]:
            if ell[h] == ell[g] + step and h not in seen:
                seen.add(h)
                todo.append(h)
    return seen


Iw = bruhat_cone(w, -1)
interval = Iw & bruhat_cone(x, 1)
degree = {g: sum(h in Iw for h in adj[g]) for g in Iw}
q = {g: n - ell[w] for g, n in degree.items()}
positive_count = sum(q[g] > 0 for g in interval)
print("x <= w:", x in Iw, "|I_w|:", len(Iw), "|[x,w]|:", len(interval))
print("Defect histogram on all of [x,w]:", sorted(Counter(q[g] for g in interval).items()))
named = (("x", x), ("w", w), ("u", u), ("z", z))
for name, g in named:
    print(name, "length:", ell[g], "in [x,w]:", g in interval,
          "d_w:", degree.get(g, "undefined"), "q_w:", q.get(g, "undefined"),
          "upward reflection neighbor of x:", g in adj[x] and g in interval and g != x)

up = [(v, y) for v, y in zip(positive, adj[x]) if y in interval and ell[y] > ell[x]]


def audit_cosets(label, coset_product):
    # A finite standard parabolic coset has a unique Bruhat maximum,
    # its longest element. Compare against the entire coset.
    M = {g for g in ell
         if all(ell[coset_product(g, h)] <= ell[g] for h in H)}
    eligible = [(v, y) for v, y in up if y in M]
    print(label, "|M|:", len(M), "membership:", {name: g in M for name, g in named})
    print("  Lengths in coset of x:", sorted(ell[coset_product(x, h)] for h in H))
    print("  Eligible neighbors (doubled normal, length, degree, defect):",
          [(v, ell[y], degree[y], q[y]) for v, y in eligible])
    hypotheses = x in Iw and x in M and w in M
    refutes = (hypotheses and positive_count > 0 and q[x] <= 0
               and not any(q[y] > 0 for _, y in eligible))
    print("  Endpoint hypotheses:", hypotheses, "positive witnesses:", positive_count,
          "counterexample under this convention:", refutes)
    return refutes


# Distinguish the two sides explicitly: an orbit under right multiplication
# is g W_J, whereas a right coset of the subgroup W_J is W_J g.
audit_cosets("g W_J (right-multiplication orbit, for comparison)", mul)
refutes = audit_cosets("W_J g (right coset as quoted)", lambda g, h: mul(h, g))
print("VERDICT:", "REFUTES" if refutes else "DOES-NOT-REFUTE")
```
