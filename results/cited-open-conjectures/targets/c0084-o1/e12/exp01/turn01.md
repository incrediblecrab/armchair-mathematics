```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="lookup34_"))
src = r'''
from collections import Counter, defaultdict, deque
from functools import lru_cache
from time import monotonic

# W = I_2(3) *_{<b>} I_2(4). A normal form is a tuple of
# alternating-factor coset representatives, followed by b^eps.
REP = ("", "a", "ba", "c", "bc", "cbc")
GEN = "abc"
E = ((), 0)
def tok(s, n):
    return (n if s == "a" else n+2) if n else 0

@lru_cache(None)
def mul(g, s):
    P, e = g
    if s == "b":
        return (P, 1-e), 1-2*e, True
    v = P[-1] if P else 0
    if not v or REP[v][-1] != s:
        return (P+(tok(s, 1+e),), 0), 1, True
    m = 3 if s == "a" else 4
    i = len(REP[v])
    if not e:
        j, f, d, canonical = max(0, i-2), int(i >= 2), -1, False
    elif i+1 == m:
        j, f, d, canonical = m-2, 1, -1, False
    elif i+2 == m:
        j, f, d, canonical = m-1, 1, 1, False
    else:
        j, f, d, canonical = i+2, 0, 1, True
    return (P[:-1]+((tok(s,j),) if j else ()), f), d, canonical

def cone(g):
    return (g[0][-1:], g[1])

C = (E,) + tuple(((v,), e) for v in range(1,6) for e in range(2)) + (((),1),)
STEP = {(u,s): (cone(h),d,c) for u in C for s in GEN
        for h,d,c in [mul(u,s)]}

@lru_cache(None)
def trim(X, H, budget):
    # X is geodesic. H may still make at most 'budget' descents.
    # Appending a letter changes only the last syllable, and removing
    # a syllable costs a descent. Both compared prefixes below are locked.
    p, e = X
    r, f = H
    n = max(0, min(len(p)-1, len(r)-1-budget))
    if p[:n] != r[:n]:
        return None
    return ((p[n:],e),(r[n:],f))

def initial():
    return E, E, 0, 0, 0, 0, E, E

def edges(k, state):
    W,Y,i,j,marked,debt,X,H = state
    for si,s in enumerate(GEN):
        V,d,can = STEP[W,s]
        if d < 0 or not can:
            continue
        Y1,dy,_ = STEP[Y,s]
        if dy < 0:
            continue  # distinguished embedding of Y in W: even a skip needs an ascent
        for dx in (0,1):  # dx=1 deletes this position from the target X
            ni = i+dx
            if ni > k:
                continue
            if dx:
                X1 = X
            else:
                X1,sg,_ = mul(X,s)
                if sg < 0:
                    continue
            label = 2*si+dx
            # (delete from Y, mark this kept Y-letter for strong exchange)
            for dj,mark in ((0,0),(0,1),(1,0)):
                nj = j+dj
                if marked+mark > 1 or nj+1+2*debt > k:
                    continue
                if dj or mark:
                    H1, nd = H, debt
                else:
                    H1,sg,_ = mul(H,s)
                    nd = debt + (sg < 0)
                budget = (k-nj-1)//2-nd
                if budget < 0:
                    continue
                u = trim(X1,H1,budget)
                if u is not None:
                    yield label, (V,Y if dj else Y1,ni,nj,marked+mark,nd,*u)

def accept(k,state):
    W,Y,i,j,marked,debt,X,H = state
    return i == k and marked and X == H and k == j+1+2*debt

def nfa(k):
    t = monotonic()
    states = [initial()]
    ids = {states[0]:0}
    out, rev, final = [], defaultdict(list), set()
    for p,state in enumerate(states):
        row = []
        if accept(k,state):
            final.add(p)
        for label, h in edges(k,state):
            q = ids.get(h)
            if q is None:
                q = ids[h] = len(states)
                states.append(h)
            row.append((label,q))
            rev[q].append(p)
        out.append(row)
    live = set(final)
    todo = list(final)
    for q in todo:
        for p in rev[q]:
            if p not in live:
                live.add(p)
                todo.append(p)
    remap = {p:i for i,p in enumerate(sorted(live))}
    assert remap[0] == 0
    rows = [tuple((a,remap[q]) for a,q in out[p] if q in live)
            for p in sorted(live)]
    print("neighbor NFA",k,"reachable",len(states),"coaccessible",len(rows),
          "live arcs",sum(map(len,rows)),"seconds",round(monotonic()-t,2),flush=True)
    return rows, {remap[p] for p in final}

def nf(word):
    g = E
    for s in word:
        g = mul(g,s)[0]
    return g

def spell(g):
    return ''.join(REP[v] for v in g[0]) + 'b'*g[1]

def direct(w):
    I = {E}
    for s in w:
        I |= {mul(g,s)[0] for g in I}
    up = defaultdict(set)
    for y in I:
        u = spell(y)
        lo = {nf(u[:i]+u[i+1:]) for i in range(len(u))}
        assert len(lo) == len(u) and lo <= I
        for h in lo:
            up[h].add(y)
    return up

def count(rows,final,w,deleted):
    v = {0:1}
    for i,s in enumerate(w):
        a = GEN.index(s)*2 + (i in deleted)
        u = Counter()
        for p,n in v.items():
            for b,q in rows[p]:
                if a == b:
                    u[q] += n
        v = u
    return sum(v.get(p,0) for p in final)
'''
(work/"engine.py").write_text(src)
print("work directory:", work, flush=True)
import sys
sys.path.insert(0,str(work))
import engine as e
from itertools import combinations, product
import pickle
from collections import Counter

# Independent short-word check of the amalgam arithmetic: braid-and-square
# equivalence by BFS in the Cayley graph of the integral geometric realization.
A = ((2,-1,-2),(-1,2,-2),(-2,-1,2))
Id = ((1,0,0),(0,1,0),(0,0,1))
def matstep(M,s):
    i = e.GEN.index(s)
    return tuple(tuple(r[j]-r[i]*A[i][j] for j in range(3)) for r in M)
level = {e.E:Id}
seen = dict(level)
for n in range(1,11):
    layer = {}
    for g,M in level.items():
        for s in e.GEN:
            h,delta,can = e.mul(g,s)
            N = matstep(M,s)
            assert len(e.spell(h)) == len(e.spell(g))+delta
            if delta > 0:
                assert can == (e.spell(h) == e.spell(g)+s)
            assert N == seen.setdefault(h,N)
            if delta > 0:
                layer[h] = N
    level = layer
assert len(set(seen.values())) == len(seen)
print("matrix cross-check, ball through length 10:",len(seen),flush=True)

k = 3
rows,final = e.nfa(k)
(work/"nfa3.pkl").write_bytes(pickle.dumps((rows,final)))
hist = Counter()
for g in seen:
    w = e.spell(g)
    if not 3 <= len(w) <= 7:
        continue
    up = e.direct(w)
    for D in combinations(range(len(w)),k):
        x = e.nf(''.join(s for i,s in enumerate(w) if i not in D))
        if len(e.spell(x)) != len(w)-k:
            continue
        n = e.count(rows,final,w,D)
        assert n == len(up[x]), (w,D,n,len(up[x]))
        hist[n-k] += 1
print("corank-three target masks checked against full intervals, by defect:",sorted(hist.items()))
```
