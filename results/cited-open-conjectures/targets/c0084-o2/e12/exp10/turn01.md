```python
from collections import Counter, deque
from functools import lru_cache
from itertools import product
from ctypes.util import find_library
from shutil import which

# Exact single-middle decision. A non-base vertex has the unique spelling
# P (ca)^m Q, m>=1, up to braids entirely inside the two finite caps.
# Indeed no braid can cross either boundary, even after changing cap spellings.
# At m=0 move the common right b of the left cap into the right cap.
class Factor:
    def __init__(self, other, order):
        self.other, self.order = other, order
        self.words = {(0, 0): ""}
        queue = deque(self.words)
        while queue:
            g = queue.popleft()
            for s in ("b", other):
                h = self.step(g, s)
                if h not in self.words:
                    self.words[h] = self.words[g] + s
                    queue.append(h)
        assert len(self.words) == 2*order

    def step(self, g, s):
        k, f = g
        return ((k + (1-2*f)*(s == self.other)) % self.order, 1-f)

    @lru_cache(None)
    def norm(self, word):
        g = (0, 0)
        for s in word:
            g = self.step(g, s)
        return self.words[g]

    @lru_cache(None)
    def interval(self, word):
        v = {""}
        for s in word:
            v |= {self.norm(u+s) for u in v}
        return frozenset(v)

    @lru_cache(None)
    def down(self, word):
        v = tuple(self.norm(word[:i]+word[i+1:]) for i in range(len(word)))
        assert len(set(v)) == len(word)
        return v

A, C = Factor("a", 3), Factor("c", 6)

@lru_cache(None)
def base(p, q):
    pb = A.norm(p+"b")
    return (pb, C.norm("b"+q)) if len(pb) < len(p) else (p, q)

@lru_cache(None)
def exits(t):
    p, q = t
    return ((A.norm(p+"a"), q), (p, C.norm("c"+q)))

@lru_cache(None)
def capdown(t, at_base):
    p, q = t
    v = [(u,q) for u in A.down(p)] + [(p,v) for v in C.down(q)]
    if at_base:
        v = [base(*z) for z in v]
    assert len(set(v)) == len(p)+len(q)
    return tuple(v)

def layer_data(L, R):
    # A reduced alternating subword a^i (ca)^m c^j fits in (ca)^n
    # precisely when m+i+j <= n, for i,j in {0,1}.
    costs = {}
    for p,q in product(A.interval(L), C.interval(R)):
        for i,j in product(range(2), repeat=2):
            t = (A.norm(p+"a"*i), C.norm("c"*j+q))
            costs[t] = min(costs.get(t, 3), i+j)
    S = tuple(frozenset(t for t,d in costs.items() if d <= k) for k in range(3))
    assert all(v in S[2] for t in S[2] for v in exits(t))
    return S

def analyze(L, R, n, S):
    layers = [frozenset(base(*t) for t in S[min(n,2)])]
    layers += [S[min(n-m,2)] for m in range(1,n+1)]
    up, qval, posabove = {}, {}, {}
    N = len(L)+2*n+len(R)
    for m, ts in enumerate(layers):
        for t in ts:
            up[m,t] = set()
    for m, ts in enumerate(layers):
        for t in ts:
            for v in capdown(t, m == 0):
                up[m,v].add((m,t))
            if m:
                # Deleting one of the 2m middle letters gives exactly the
                # words a(ca)^s and (ca)^s c, once each, 0<=s<m.
                for v in exits(t):
                    up[0,base(*v)].add((m,t))
                    for s in range(1,m):
                        up[s,v].add((m,t))
    length = lambda x: 2*x[0] + sum(map(len,x[1]))
    for x, ys in up.items():
        assert all(length(y)>length(x) for y in ys)
        qval[x] = len(ys) - (N-length(x))
        assert qval[x] >= 0
    hits = Counter()
    for x in sorted(up, key=length, reverse=True):
        posabove[x] = qval[x]>0 or any(posabove[y] for y in up[x])
        if qval[x]==0 and posabove[x]:
            detectors = sum(qval[y]>0 for y in up[x])
            hits[detectors] += 1
            if not detectors:
                todo, seen = [x], {x}
                while todo:
                    v = todo.pop()
                    if qval[v]>0:
                        break
                    todo.extend(up[v]-seen)
                    seen.update(up[v])
                spell = lambda x: x[1][0]+"ca"*x[0]+x[1][1] or "e"
                print("CANDIDATE", "w", L+"ca"*n+R, "x", spell(x),
                      "z", spell(v), "d(z)", N+qval[v], "d(x)", N,
                      "full upward star", sorted((spell(y),N+qval[y]) for y in up[x]),
                      flush=True)
                raise SystemExit
    union = lambda f: frozenset(t for m,t in up if m and f[m,t])
    state = (union(qval), union(posabove))
    bq = {t:qval[0,t] for t in layers[0]}
    # Slope in base defect when one more bulk level is inserted.
    slopes = Counter(base(*v) for t in S[2] for v in exits(t))
    slopes = {t:slopes[t]-2 for t in bq}
    return state, bq, slopes, hits, len(up), sum(v>0 for v in qval.values())

totals, tails, qualifying = Counter(), Counter(), Counter()
for L,R in product(A.words.values(), C.words.values()):
    S = layer_data(L,R)
    prevstate = prevbase = None
    for n in range(1,2*len(S[2])+9):
        state,bq,slopes,hits,size,npos = analyze(L,R,n,S)
        totals["explicit tops"] += 1
        totals["explicit pairs"] += size
        totals["positive pairs"] += npos
        qualifying.update(hits)
        if n>=3:
            assert all(slopes[t]>=0 and bq[t]==prevbase[t]+slopes[t] for t in bq)
        # Exact transfer certificate, not a stabilization assumption:
        # increasing n inserts a bulk layer just above the base. Old non-base
        # vertices shift m -> m+1, preserving all their upward edges and coranks.
        # Each new bulk type has both exits in every higher bulk layer, so its
        # defect is independent of the number of such layers (2 edges vs 2
        # units of corank). Its positive-neighbor and reach predicates use only
        # the two higher unions, and same-level edges. Thus unchanged unions
        # certify a fixed point of the transfer. Base adjacency to higher
        # positives/reachable vertices also uses only those unions. Positive
        # base slopes cannot subsequently change status once already positive.
        if n>=4 and state==prevstate and all(not slopes[t] or bq[t]>0 for t in bq):
            tails[n] += 1
            break
        prevstate,prevbase = state,bq
    else:
        raise AssertionError(("no transfer certificate",L,R))
print("single-middle (3,6,inf):",dict(totals))
print("fixed-point certificates by n:",sorted(tails.items()),
      "qualifying zero histogram:",sorted(qualifying.items()))
print("available for three-run engine:",which("g++"),find_library("isl"),find_library("z3"))
```
