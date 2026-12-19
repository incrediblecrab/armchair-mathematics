```python
from collections import Counter
from functools import cache, lru_cache
from time import monotonic

# Coordinates of w^{-1} rho for right multiplication, or w rho for
# left multiplication. Cartan products for ab, bc, ac are 1, 2, 4.
E = (1, 1, 1)
def step(v, s):
    a, b, c = v
    if s == 0: return (-a, b+a, c+2*a)
    if s == 1: return (a+b, -b, c+2*b)
    return (a+2*c, b+c, -c)

def val(word):
    v = E
    for s in word:
        v = step(v, s)
    return v

@cache
def length(v):
    if v == E: return 0
    s = next(i for i in range(3) if v[i] < 0)
    return 1 + length(step(v, s))

@cache
def strip(v, s):
    return step(v, s) if v[s] < 0 else v

p, r, g = (1,0,1), (2,), (1,2,1)
def alt(i, side):
    return sum(((p,r)[(side+t)%2] for t in range(i)), ()) + g

def text(word):
    return ''.join('abc'[s] for s in word) or 'e'

def tops_for(j):
    k = 2*j+2
    req = tuple(val(alt(k,i)) for i in range(2))
    ban = tuple(val(alt(k+1,i)) for i in range(2))
    L = max(map(length,req)) + 6
    tops = []
    # Prepend letters. For each target, greedy right-descent stripping
    # decides subword containment. A forbidden target, once present, stays.
    def visit(word, left, a, b, c, d):
        n = len(word)
        if c == E or d == E or n+max(length(a),length(b)) > L:
            return
        if a == b == E:
            tops.append(word)
        if n == L: return
        for s in range(3):
            if left[s] <= 0: continue
            h = step(left,s)
            # Unique reduced spelling: always strip the least left descent.
            if any(h[t] < 0 for t in range(s)): continue
            visit((s,)+word, h, strip(a,s),strip(b,s),strip(c,s),strip(d,s))
    visit((), E, *req, *ban)
    print("j",j,"required lengths",tuple(map(length,req)),"bound",L,
          "realized by length",dict(sorted(Counter(map(len,tops)).items())),
          "total",len(tops),flush=True)
    return sorted(tops)

class LocalGroup:
    def __init__(self):
        self.coords, self.ids = [E], {E:0}
        self.R, self.n = [[-1]*3], [0]
        self.down, self.up = [()], [set()]
        @lru_cache(maxsize=80)
        def ideal(word):
            if not word: return {0}
            P = ideal(word[:-1])
            s = word[-1]
            return P.union(self.mul(u,s) for u in P)
        self.ideal = ideal

    def mul(self,u,s):
        v = self.R[u][s]
        if v != -1: return v
        h = step(self.coords[u],s)
        v = self.ids.get(h)
        if v is None:
            v = self.ids[h] = len(self.n)
            self.coords.append(h)
            self.n.append(self.n[u]+(1 if self.coords[u][s]>0 else -1))
            self.R.append([-1]*3)
            self.down.append(None)
            self.up.append(set())
        self.R[u][s], self.R[v][s] = v, u
        return v

    def elem(self,word):
        u = 0
        for s in word: u = self.mul(u,s)
        return u

    def spelling(self,u):
        out = []
        while u:
            s = next(i for i in range(3) if self.coords[u][i]<0)
            out.append(s)
            u = self.mul(u,s)
        return text(reversed(out))

    def index(self,u):
        D = self.down[u]
        if D is None:
            s = next(i for i in range(3) if self.coords[u][i]<0)
            v = self.mul(u,s)
            D = (v,)+tuple(self.mul(t,s) for t in self.index(v))
            assert len(set(D)) == self.n[u] and all(self.n[t]<self.n[u] for t in D)
            self.down[u] = D
            for t in D: self.up[t].add(u)
        return D

def inspect_family(j,tops,deadline):
    k = 2*j+2
    G = LocalGroup()
    y = G.elem((p+r)*j+g)
    lev = [{G.elem(alt(i,s)) for s in range(2)} for i in range(k+2)]
    assert list(map(len,lev)) == [1]+[2]*(k+1)
    assert all(G.n[h]>G.n[G.elem(g)] for h in lev[1])
    slice_set = set.union(*lev[:-1])
    S, best = Counter(), None
    for word in tops:
        if monotonic()>deadline:
            break
        I, L = G.ideal(word), len(word)
        assert lev[k] <= I and I.isdisjoint(lev[k+1]) and slice_set <= I
        assert G.n[G.elem(word)] == L
        for u in I: G.index(u)
        def deg(u):
            return G.n[u]+len(G.up[u] & I)
        S['realized'] += 1
        if deg(y) != L: continue
        S['zero_y'] += 1
        pos = [z for z in G.up[y] & slice_set if deg(z)>L]
        if not pos: continue
        S['zero_y_positive_slice_neighbor'] += 1
        z = min(pos,key=lambda t:(G.n[t],G.spelling(t)))
        for x in G.down[y]:
            if G.n[x]+1 != G.n[y] or x in slice_set: continue
            S['outside_lower_cover_triples'] += 1
            if deg(x) != L: continue
            S['zero_outside_lower_cover_triples'] += 1
            hits = [(u,deg(u)) for u in G.up[x] & I]
            h = sum(d>L for _,d in hits)
            S['detectors='+str(h)] += 1
            key = (h,L,text(word),G.spelling(x))
            if best is None or key < best[0]:
                best = (key,dict(w=text(word),x=G.spelling(x),y=G.spelling(y),
                    z=G.spelling(z),size=len(I),degrees=(deg(x),deg(y),deg(z)),
                    upward=sorted((G.spelling(u),d) for u,d in hits)))
                if h == 0: print('CANDIDATE',best,flush=True)
    print("j",j,"tested",S['realized'],"of",len(tops),dict(S),"best",best,flush=True)
    G.ideal.cache_clear()

start = monotonic()
families = [tops_for(j) for j in range(4)]
for j,tops in enumerate(families):
    inspect_family(j,tops,start+255)
```
