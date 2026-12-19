```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="forced-c6-", dir="."))
src = r'''
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import cache
from time import monotonic

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def project(m, S):
    return sum(((m >> v) & 1) << j for j,v in enumerate(S))

def append(g,m):
    return tuple(a | (((m>>v)&1)<<len(g)) for v,a in enumerate(g)) + (m,)

H = tuple((1<<((v-1)%6)) | (1<<((v+1)%6)) for v in range(6))
def graph(sig):
    g = H
    for m in sig:
        g = append(g,m)
    return g

def code(g,S):
    return sum(((g[v]>>w)&1)<<j for j,(v,w) in enumerate(combinations(S,2)))

bad1,bad2 = {},{}
for p in permutations(range(6)):
    if p[0] < p[-1]:
        a = [0]*6
        for v,w in zip(p,p[1:]):
            a[v] |= 1<<w
            a[w] |= 1<<v
        bad1.setdefault(code(a,range(5)),set()).add(a[5])
        if a[4]&32:
            bad2.setdefault((code(a,range(4)),a[4]&15),set()).add(a[5]&15)

@cache
def classes(n,S):
    c = [0]*(1<<len(S))
    for m in range(1<<n):
        c[project(m,S)] |= 1<<m
    return c

@cache
def types(g):
    n = len(g)
    ok = (1<<(1<<n))-1
    for S in combinations(range(n),5):
        d = bad1.get(code(g,S))
        if d:
            c = classes(n,S)
            for x in d:
                ok &= ~c[x]
    return ok

@cache
def maskedges(g):
    ok = types(g)
    masks = tuple(bits(ok))
    edges = [0]*(1<<len(g))
    for m in masks:
        edges[m] = ok
    for S in combinations(range(len(g)),4):
        h = code(g,S)
        c = classes(len(g),S)
        for a in range(16):
            ban = sum(c[b] for b in bad2.get((h,a),()))
            if ban:
                for m in bits(c[a]&ok):
                    edges[m] &= ~ban
    return tuple(edges)

dihed = [tuple((a+d*j)%6 for j in range(6)) for a in range(6) for d in (1,-1)]
def signatures(g):
    for p in dihed:
        for ext in permutations(range(6,len(g))):
            q = p+ext
            yield tuple(project(g[v],q[:j]) for j,v in enumerate(q) if j>=6), q

BASE = ((),(5,),(11,),(21,),(5,85),(7,89),(11,42),(11,54))
class Library:
    def __init__(self, seeds=BASE):
        reps = sorted({min(sig for sig,q in signatures(graph(s))) for s in seeds},
                      key=lambda s:(len(s),s))
        self.gs = [graph(s) for s in reps]
        self.sig = reps
        index = {}
        for j,g in enumerate(self.gs):
            for sig,q in signatures(g):
                index[sig] = j,q  # q maps these labels to rep labels
        self.index = index
        self.pl = [list(combinations_with_replacement(range(len(g)),3)) for g in self.gs]
        self.ix = [{C:i for i,C in enumerate(P)} for P in self.pl]
        self.moves,self.transfer = [],[]
        for j,g in enumerate(self.gs):
            n = len(g)
            ext = list(range(6,n))
            moves, transfer = [],[]
            for C in self.pl[j]:
                moves.append(sorted({self.ix[j][tuple(sorted(d))] for d in
                                      product(*(tuple(bits(g[v]|(1<<v))) for v in C))}))
                transfer.append([])
            # A cop may name the visible robber and forget unoccupied exterior
            # witnesses. An arc is an implication of capture at the SAME horizon.
            for m in bits(types(g)):
                k = append(g,m)
                for size in range(min(1,len(ext))+1):
                    for S in combinations(ext,size):
                        order = tuple(range(6))+S+(n,)
                        sig = tuple(project(k[v],order[:i]) for i,v in enumerate(order) if i>=6)
                        if sig not in index:
                            continue
                        jj,q = index[sig]
                        mp = dict(zip(order,q))
                        for i,C in enumerate(self.pl[j]):
                            if all(v in mp for v in C) and not any((m>>v)&1 for v in C):
                                ii = self.ix[jj][tuple(sorted(mp[v] for v in C))]
                                transfer[i].append((1<<(n+m),jj,ii,1<<mp[n]))
            self.moves.append(moves)
            self.transfer.append(transfer)

    def play(self, allowed, limit=80):
        # Only masks in 'allowed' may have an edge to a cycle-zero vertex.
        # Zero vertices themselves are retained, and zero-to-zero is unrestricted.
        A,U,initial = [],[],[]
        for j,g in enumerate(self.gs):
            n = len(g)
            assert all((g[v]&63)!=0 for v in range(6,n))
            ok = types(g)
            for m in tuple(bits(ok)):
                if (m&63)==0 and any((g[v]&63) not in allowed for v in bits(m)):
                    ok ^= 1<<m
            zero = sum(1<<m for m in bits(ok) if m&63==0)
            barred = sum(1<<m for m in bits(ok) if m&63 and (m&63) not in allowed)
            adj = [a|(1<<i) for i,a in enumerate(g)] + [0]*(1<<n)
            for m in bits(ok):
                e = maskedges(g)[m]&ok
                if m&63==0:
                    e &= ~barred
                elif (m&63) not in allowed:
                    e &= ~zero
                adj[n+m] = m | ((e | (1<<m))<<n)
                for v in bits(m):
                    adj[v] |= 1<<(n+m)
            universe = ((1<<n)-1)|(ok<<n)
            A.append(adj)
            U.append(universe)
            initial.append([universe & ~(adj[a]|adj[b]|adj[c]) for a,b,c in self.pl[j]])
        W = [L.copy() for L in initial]
        root = self.ix[0][(1,2,3)]
        f = [(0,2,4),(0,1,2),(2,3,4)]
        fi = [self.ix[0][C] for C in f]
        rfirst = [list(bits(A[0][5]&W[0][i])) for i in fi]
        first_rank = [None]*3
        rank = None
        for turn in range(2,limit+1):
            NEW = []
            for j,g in enumerate(self.gs):
                near, memo = [],{}
                adj = A[j]
                for s in W[j]:
                    if s not in memo:
                        b = 0
                        for r in bits(s):
                            b |= adj[r]
                        memo[s] = b
                    near.append(memo[s])
                layer = []
                for i,s in enumerate(W[j]):
                    for d in self.moves[j][i]:
                        s &= near[d]
                        if not s:
                            break
                    layer.append(s)
                NEW.append(layer)
                if j==0:
                    for a,i in enumerate(fi):
                        if first_rank[a] is None and not (near[i] & (1<<5)):
                            first_rank[a] = turn
            # Targets of transfer arcs are named robber positions, while
            # sources are unnamed. One pass therefore saturates these arcs.
            for j,g in enumerate(self.gs):
                for i,arcs in enumerate(self.transfer[j]):
                    s = NEW[j][i]
                    for b,jj,ii,d in arcs:
                        if s&b and not (NEW[jj][ii]&d):
                            s &= ~b
                    NEW[j][i] = s
            if rank is None and not (NEW[0][root] & (1<<5)):
                rank = turn
            if NEW==W:
                return rank,first_rank,turn,[list(bits(A[0][5]&NEW[0][i])) for i in fi]
            W = NEW
        return rank,first_rank,limit,None

def orbit(m):
    return frozenset(project(m,p) for p in dihed)
'''
path = work/"masks.py"
path.write_text(src)
print("Reusable module:", path, flush=True)
exec(compile(src,str(path),"exec"))
lib = Library()
gate = {m for m in bits(types(H)) if m and (types(append(H,m))>>64)&1}
orbits = sorted({orbit(m) for m in gate},key=min)
print("Core reps, number labeled:",lib.sig,len(lib.index))
print("Gateway orbits:",[(min(o),len(o)) for o in orbits],flush=True)
regimes = [("all",gate),("none",set())]
regimes += [("only orbit "+str(min(o)),o) for o in orbits]
regimes += [("at least "+str(d)+" neighbors",{m for m in gate if m.bit_count()>=d})
            for d in (3,4,5)]
for name,allowed in regimes:
    rank,first,term,surv = lib.play(allowed)
    print(name,"initial rank",rank,"pincer,left,right",first,"fixed by",term,
          "surviving first replies",surv,flush=True)
```
