```python
from collections import Counter
from functools import cache

S = "012"
key = lambda w: (len(w), w)
CAP = 13

# Columns u,v and translation o of the affine map o + X*u + Y*v.
def affine_step(g, s):
    a, b, c, d, x, y = g
    if s == "0":
        return -a, -b, c, d, x + 2*a, y + 2*b
    if s == "1":
        return c, d, a, b, x, y
    return a, b, -c, -d, x, y

# Amalgam normal form: alternating nonidentity transversals, then 1^b.
# In the factor with outer letter a, the transversals are e,a,1a,a1a.
# The following are the four pairs interchanged by right multiplication by a.
outer = {}
for p, r in [((0,0),(1,0)), ((0,1),(2,0)),
             ((1,1),(3,0)), ((2,1),(3,1))]:
    outer[p], outer[r] = r, p

def amalgam_step(g, s):
    seq, b = g
    if s == "1":
        return seq, 1-b
    k = 0
    if seq and seq[-1][0] == s:
        k = seq[-1][1]
        seq = seq[:-1]
    k, b = outer[k, b]
    return (seq + ((s, k),) if k else seq), b

class Ball:
    def __init__(self, identity, step):
        self.right = {}
        names = {identity: ""}
        layer = [identity]
        for _ in range(CAP):
            fresh = []
            for g in layer:
                w = names[g]
                for s in S:
                    h = step(g, s)
                    if h not in names:
                        names[h] = w+s
                        fresh.append(h)
                    v = names[h]
                    self.right[w, s] = v
                    self.right[v, s] = w
            layer = fresh
        self.words = sorted(names.values(), key=key)

    @cache
    def read(self, raw):
        return self.right[self.read(raw[:-1]), raw[-1]] if raw else ""

    def desc(self, w):
        return [s for s in S if (w,s) in self.right
                and len(self.right[w,s]) < len(w)]

    @cache
    def reduced(self, w):
        if not w:
            return ("",)
        return tuple(sorted(p+s for s in self.desc(w)
                            for p in self.reduced(self.right[w,s])))

    @cache
    def deletions(self, w):
        out = {self.read(w[:i] + w[i+1:]) for i in range(len(w))}
        assert len(out) == len(w) and all(len(v) < len(w) for v in out)
        return out

    def interval(self, w):
        I = {""}
        for s in w:
            I |= {self.right[v,s] for v in I}
        return I

    def graph(self, w):
        I = self.interval(w)
        up = {v: set() for v in I}
        for y in I:
            for v in self.deletions(y):
                up[v].add(y)
        q = {v: len(v) + len(up[v]) - len(w) for v in I}
        assert min(q.values()) >= 0 and q[w] == 0
        # First positive vertex in shortlex at or above v, if one exists.
        above = {}
        for v in sorted(I, key=key, reverse=True):
            if q[v]:
                above[v] = v
            else:
                zs = [above[y] for y in up[v] if y in above]
                if zs:
                    above[v] = min(zs, key=key)
        return q, up, above

    @cache
    def Rprime(self, x, y):
        if len(x) >= len(y):
            return 0
        s, ys = y[-1], y[:-1]
        xs = self.right[x,s]
        d = self.Rprime(xs, ys)
        if len(xs) < len(x):
            return d
        # Differentiate q R_{xs,ys} + (q-1) R_{x,ys} at 1.
        return d + int(xs == ys) + int(x == ys)

    def verify(self, W, X, Z, graph):
        q, up, _ = graph
        if Z is not None:
            assert X in self.interval(Z) and q[Z] > 0
        for v in {X} | up[X] | ({Z} if Z is not None else set()):
            edges = {y for y in q if self.Rprime(v,y) == 1}
            assert edges == up[v] and q[v] == len(edges) + len(v) - len(W)

D = Ball((1,0,0,1,0,0), affine_step)
U = Ball(((),0), amalgam_step)
seed = "1012101"
assert D.reduced(seed) == (seed,)
assert D.read("02") == D.read("20") and U.read("02") != U.read("20")

chosen = []
for w in D.words:
    if set(w) != set(S) or D.desc(w) != ["1"]:
        continue
    g = D.graph(w)
    q, up, above = g
    bases = {v for v in above if q[v] == 0 and "1" in D.desc(v)}
    if bases:
        chosen.append((w, g, bases))

seedrow = next(row for row in chosen if row[0] == seed)
assert "01" in seedrow[2]
rows = [seedrow] + [row for row in chosen if row[0] != seed][:15]
print("Eligible logged-type tops through length 13:", len(chosen),
      "; selected:", len(rows))

def labels(up, q, x):
    return [(v, q[v]) for v in sorted(up[x], key=key)]

totals, transitions = Counter(), Counter()
best_drop = None
for w, downstairs, bases in rows:
    dq, du, da = downstairs
    lifts = []
    for r in D.reduced(w):
        W = U.read(r)
        if W not in lifts:
            assert W == r
            lifts.append(W)
            if len(lifts) == 4:
                break

    if w == seed:
        print("SEED downstairs: X=01, upward neighbors:defects",
              labels(du, dq, "01"))
    local = Counter()
    for W in lifts:
        upstairs = U.graph(W)
        q, up, above = upstairs
        for X in sorted(q, key=key):
            x = D.read(X)
            if x not in bases:
                continue
            local["tested"] += 1
            Z = above.get(X)
            if w == seed and x == "01":
                U.verify(W, X, Z, upstairs)
                print("SEED upstairs:", "W", W, "X", X, "q(X)", q[X],
                      "first positive at/above", None if Z is None else (Z,q[Z]),
                      "upward neighbors:defects", labels(up,q,X))
            if q[X] > 0:
                local["base became positive"] += 1
                continue
            if Z is None:
                local["regular above"] += 1
                continue
            n0 = sum(dq[y] > 0 for y in du[x])
            n1 = sum(q[y] > 0 for y in up[X])
            transitions[n0,n1] += 1
            local["zero below positive"] += 1
            if n1 < n0 and (best_drop is None or n0-n1 > best_drop[0]):
                best_drop = (n0-n1, w, x, W, X, Z, q[Z],
                             labels(du,dq,x),
                             [(y,D.read(y),q[y]) for y in sorted(up[X],key=key)])
            if n1 == 0:
                U.verify(W, X, Z, upstairs)
                local["hits"] += 1
                print("HIT (J empty): W", W, "X", X, "q(X)", q[X],
                      "Z", Z, "q(Z)", q[Z],
                      "complete upward neighbors:defects", labels(up,q,X))
    totals.update(local)
    print("TOP", w, "qualifying bases", len(bases), "lifts", lifts,
          "counts", dict(local))

print("TOTAL", dict(totals))
print("Survivor histogram (downstairs positive neighbors, upstairs positive neighbors):",
      sorted(transitions.items()))
print("Largest drop (drop,w,x,W,X,Z,q(Z),down neighbors:q,up neighbors:projection:q):",
      best_drop)
```
