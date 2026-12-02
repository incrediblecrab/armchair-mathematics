```python
from itertools import combinations, product
from collections import Counter
import numpy as np

def key(a):
    return a if a > 0 else 32 + a  # 1 < ... < n < -n < ... < -1

class Quotient:
    def __init__(self, n, even):
        self.n, self.even = n, even
        A = range(1, n + 1)

        def maximum(a, b, c):
            head = tuple(sorted((a, b), key=key, reverse=True)) + (c,)
            tail = [-i for i in A if i not in (abs(a), abs(b), abs(c))]
            if even and (sum(i < 0 for i in head) + len(tail)) % 2:
                tail[-1] *= -1
            return head + tuple(tail)

        self.V = sorted((maximum(a*u, b*v, c*h)
                         for a, b in combinations(A, 2) for c in A if c not in (a, b)
                         for u, v, h in product((1, -1), repeat=3)),
                        key=lambda p: (self.length(p), p))
        self.idx = {p: i for i, p in enumerate(self.V)}
        self.L = np.array([self.length(p) for p in self.V])
        N = len(self.V)
        self.T = [(a, b, h) for a, b in combinations(A, 2) for h in (1, -1)]
        if not even:
            self.T += [(a, a, -1) for a in A]
        tables = []
        for a, b, h in self.T:
            f = {i: i for i in A}
            f[a], f[b] = h*b, h*a
            f.update({-i: -f[i] for i in A})
            tables.append(f)
        self.raw = [[tuple(map(f.__getitem__, p)) for f in tables] for p in self.V]
        headid = {p[:3]: i for i, p in enumerate(self.V)}
        def project(p):
            a, b, c = p[:3]
            return headid[(a, b, c) if key(a) > key(b) else (b, a, c)]
        self.P = np.array([[project(p) for p in row] for row in self.raw], dtype=np.int16)
        self.actual = np.array([[p in self.idx for p in row] for row in self.raw])
        self.up = self.actual & (self.L[self.P] > self.L[:, None])
        simple = [(i, i+1, 1) for i in range(1, n)]
        simple.append((n-1, n, -1) if even else (n, n, -1))
        S = [self.T.index(t) for t in simple]
        assert all(np.array_equal(self.P[self.P[:, t], t], np.arange(N))
                   for t in range(len(self.T)))

        # Rows are ideals on cosets. If w = s*p is reduced with p maximal,
        # the subword property gives I(w) = I(p) union s*I(p).
        self.I = np.zeros((N, N), dtype=bool)
        self.I[0, 0] = True
        for w in range(1, N):
            t = next(t for t in S if self.L[self.P[w, t]] < self.L[w])
            p = self.P[w, t]
            assert self.actual[w, t] and self.L[p] + 1 == self.L[w]
            self.I[w] = self.I[p] | self.I[p, self.P[:, t]]
        assert self.I[-1].all() and self.I.diagonal().all()

        self.deg = np.empty((N, N), dtype=np.int16)
        self.need = np.zeros((N, N), dtype=bool)
        for w, row in enumerate(self.I):
            d = self.deg[w] = row[self.P].sum(axis=1)
            assert d[w] == self.L[w] and (d[row] >= self.L[w]).all()
            pos = row & (d > self.L[w])
            self.need[w] = row & (d == self.L[w]) & self.I[pos].any(axis=0)

    def length(self, p):
        # For i<j, count the negative images of both e_i-e_j and e_i+e_j.
        return (0 if self.even else sum(a < 0 for a in p)) + sum(
            2*(a < 0) if abs(a) < abs(b) else 1
            for i, a in enumerate(p) for b in p[i+1:])

    def eligible(self, w, x):
        return self.up[x] & self.I[w, self.P[x]]

    def positive_edges(self, w, x):
        return self.eligible(w, x) & (self.deg[w, self.P[x]] > self.L[w])

    def summary(self):
        zero = self.I & (self.deg == self.L[:, None])
        return len(self.V), len(self.T), int(self.I.sum()), int(zero.sum()), int(self.need.sum())

B = Quotient(7, False)
print("B7: maxima, reflections, comparable, zero, need:", B.summary(), flush=True)
assert B.summary() == (840, 49, 197498, 92309, 322)
D = Quotient(8, True)
V, L = D.V, D.L
lift = np.array([D.idx[p + ((-8 if sum(a < 0 for a in p) % 2 else 8),)] for p in B.V])
fixed = np.array([abs(p[-1]) == 8 for p in V])
fork = np.array([b == 8 for a, b, h in D.T])
flip = np.array([a == b for a, b, h in B.T])
assert fixed.sum() == len(lift) and np.array_equal(D.I[np.ix_(lift, lift)], B.I)

def split(w, x):
    pe = D.positive_edges(w, x)
    a, b = int((pe & ~fork).sum()), int((pe & fork).sum())
    if fixed[w] and fixed[x]:
        for i in range(1, 8):
            assert pe[D.T.index((i, 8, 1))] == pe[D.T.index((i, 8, -1))]
    return a, b

def status(w, x):
    if D.deg[w, x] > L[w]:
        return "source positive"
    if not D.need[w, x]:
        return "no positivity above"
    a, b = split(w, x)
    return ("both" if a and b else "first seven only" if a else
            "involving 8 only" if b else "HIT")

seedstat, mechanism, seedhist = Counter(), Counter(), Counter()
samples = {}
for bw, bx in zip(*B.need.nonzero()):
    w, x = int(lift[bw]), int(lift[bx])
    st = status(w, x)
    bp = B.positive_edges(bw, bx)
    bt = "both" if bp[flip].any() and bp[~flip].any() else "flip only" if bp[flip].any() else "swap only"
    seedstat[st] += 1
    mechanism[(bt, st)] += 1
    if D.need[w, x]:
        seedhist[split(w, x)] += 1
        if st in ("HIT", "involving 8 only"):
            samples.setdefault("lift: " + st, (w, x))
print("322 lifted pairs:", dict(seedstat))
print("B witness types -> D outcome:", dict(sorted(mechanism.items())))
print("Lifted pairs still needing an edge, exact (#first-seven,#involving-8):", dict(sorted(seedhist.items())))

hist, byfixed, jumps = Counter(), Counter(), Counter()
ineligible = 0
for w, x in zip(*D.need.nonzero()):
    a, b = split(w, x)
    hist[a, b] += 1
    st = status(w, x)
    byfixed[bool(fixed[x]), bool(fixed[w]), st] += 1
    ys = D.P[x, D.positive_edges(w, x)]
    jump = min((int(L[y]-L[x]) for y in ys), default=0)
    jumps[jump] += 1
    if (D.I[w, D.P[x]] & (D.deg[w, D.P[x]] > L[w]) & ~D.actual[x]).any():
        # A nonmaximal product in a positive coset need not be above x.
        if any(D.length(p) > L[x] for t, p in enumerate(D.raw[x])
               if not D.actual[x,t] and D.I[w,D.P[x,t]] and D.deg[w,D.P[x,t]] > L[w]):
            ineligible += 1
    if st == "HIT" or (st == "involving 8 only" and fixed[x] and fixed[w]) or jump > 1:
        samples.setdefault(("all: " + st) if jump <= 1 else "all: no positive cover", (int(w), int(x)))
print("D8: maxima, reflections, comparable, zero, need:", D.summary())
print("All needing an edge, exact (#first-seven,#involving-8):", dict(sorted(hist.items())))
print("(fixed x, fixed w, outcome):", dict(sorted(byfixed.items())))
print("Smallest positive eligible jump (0 = failure):", dict(sorted(jumps.items())))
print("Need pairs also having an ineligible positive upward product:", ineligible)

# Independent full-group membership: greedily match a reduced word backwards.
def descent(p, s):
    if s < 8:
        return key(p[s-1]) > key(p[s])
    return key(p[-2]) > key(-p[-1])

def right(p, s):
    q = list(p)
    if s < 8:
        q[s-1], q[s] = q[s], q[s-1]
    else:
        q[-2], q[-1] = -q[-1], -q[-2]
    return tuple(q)

def peel(p):
    seq = []
    while p != tuple(range(1, 9)):
        s = next(i for i in range(1, 9) if descent(p, i))
        seq.append(s)
        p = right(p, s)
    return seq

def below(p, peeled_top):
    for s in peeled_top:
        if descent(p, s):
            p = right(p, s)
    return p == tuple(range(1, 9))

def show(tag, w, x):
    word = peel(V[w])
    assert len(word) == L[w] and below(V[x], word)
    def degree(i):
        d = sum(below(p, word) for p in D.raw[i])
        assert d == D.deg[w,i]
        return d
    print(tag, "x =", V[x], "(length, degree)", (int(L[x]), degree(x)),
          "w =", V[w], "(length, degree)", (len(word), degree(w)))
    poss = np.flatnonzero(D.I[w] & D.I[:,x] & (D.deg[w] > L[w]))
    if len(poss):
        z = int(poss[0])
        assert below(V[x], peel(V[z])) and below(V[z], word)
        print("  positive z =", V[z], "(length, degree)", (int(L[z]), degree(z)))
    else:
        print("  no positive z above x")
    E = []
    for t, p in enumerate(D.raw[x]):
        ok = (D.length(p) > L[x] and below(p, word)
              and all(descent(p,s) for s in (1,4,5,6,7,8)))
        assert ok == D.eligible(w,x)[t]
        if ok:
            a,b,h = D.T[t]
            E.append((("D" if h == 1 else "P")+str(a)+str(b),
                      D.length(p)-int(L[x]), degree(D.idx[p])))
    print("  every eligible (left label, length jump, full degree):", E)

bx = B.idx[(5,4,-6,-1,-2,-3,-7)]
bw = B.idx[(-4,-5,-7,-1,-2,-3,-6)]
show("Named near miss after lifting", int(lift[bw]), int(lift[bx]))
if not samples and D.need.any():
    w,x = next(zip(*D.need.nonzero()))
    samples["first D8 pair needing a witness"] = (int(w),int(x))
for tag, (w,x) in samples.items():
    show(tag, w, x)
```
