```python
import tempfile
from pathlib import Path

wd = Path(tempfile.mkdtemp(prefix="square9_"))
src = r'''
from itertools import combinations
from functools import lru_cache
from math import comb
from collections import Counter

class Map:
    def __init__(self, faces):
        self.faces = faces
        D = sum(map(len, faces))
        self.m = D // 2
        self.fid = fid = [0]*D
        self.nxt = nxt = [0]*D
        self.prv = prv = [0]*D
        for j,f in enumerate(faces):
            for i,d in enumerate(f):
                fid[d] = j
                nxt[f[i-1]] = d
                prv[d] = f[i-1]
        self.v = v = [-1]*D
        self.star = star = []
        for d in range(D):
            if v[d] >= 0:
                continue
            t, s = d, []
            while v[t] < 0:
                v[t] = len(star)
                s.append(t)
                t = nxt[t^1]
            assert t == d
            star.append(tuple(s))
        self.n = len(star)
        assert self.n - self.m + len(faces) == 2

    def canon(self, all_charts=False):
        D = 2*self.m
        v, fid = self.v, self.fid
        deg = [len(s) for s in self.star]
        fl = [len(f) for f in self.faces]
        seeds, sig = [], None
        for flip in (0,1):
            for d in range(D):
                s = (fl[fid[d]], fl[fid[d^1]], deg[v[d^flip]], deg[v[d^flip^1]])
                if sig is None or s < sig:
                    seeds, sig = [], s
                if s == sig:
                    seeds.append((d,flip))
        best, charts = None, []
        for d,flip in seeds:
            p = self.prv if flip else self.nxt
            lab = [-1]*D
            order, sizes = [], []
            cursor = 0
            while True:
                k = len(order)
                while lab[d] < 0:
                    lab[d] = len(order)
                    order.append(d)
                    d = p[d]
                sizes.append(len(order)-k)
                while cursor < len(order) and lab[order[cursor]^1] >= 0:
                    cursor += 1
                if cursor == len(order):
                    break
                d = order[cursor]^1
            key = (bytes(sizes), bytes(lab[t^1] for t in order))
            if best is None or key < best:
                best, charts = key, []
            if all_charts and key == best:
                verts = tuple(dict.fromkeys(v[t^flip] for t in order))
                edges = tuple(dict.fromkeys(t//2 for t in order))
                charts.append((verts,edges))
        return charts if all_charts else best

def cores(N):
    # All simple biconnected spanning submaps have open ear decompositions.
    # Deleted parallel edges can subsequently be reinserted in faces. Deleting
    # a redundant parallel edge only merges faces and never creates a digon.
    lim = 3*N-6
    levels = [{} for _ in range(lim+1)]
    for n in range(3,N+1):
        a = tuple(range(0,2*n,2))
        H = Map((a,tuple(t^1 for t in reversed(a))))
        levels[n][H.canon()] = H
    for m in range(3,lim+1):
        for H in levels[m].values():
            if H.n == N:
                yield H
            F = H.faces
            for fi,f in enumerate(F):
                for i,j in combinations(range(len(f)),2):
                    for L in range(1, min(1+N-H.n,lim-m)+1):
                        if L == 1 and (j-i == 1 or j-i == len(f)-1):
                            continue
                        a = tuple(range(2*m,2*(m+L),2))
                        G = Map(F[:fi]+F[fi+1:]+(
                            f[i:j]+tuple(t^1 for t in reversed(a)),
                            a+f[j:]+f[:i]))
                        if max(map(len,G.star)) <= 9:
                            key = G.canon()
                            if key not in levels[m+L]:
                                levels[m+L][key] = G
        levels[m].clear()

@lru_cache(None)
def comps(r,n):
    if n == 0:
        return ((),) if r == 0 else ()
    if n == 1:
        return ((r,),)
    return tuple((i,)+t for i in range(r+1) for t in comps(r-i,n-1))

def roots(H):
    charts = H.canon(True)
    V0,E0 = charts[0]
    done = set()
    for pos,u in enumerate(V0):
        if u in done or len(H.star[u]) > 4:
            continue
        done.update(V[pos] for V,E in charts)
        yield u, E0, sorted({E for V,E in charts if V[pos] == u and E != E0})

def weights(H,root,E0,others):
    n,m = H.n,H.m
    targets = [4 if u == root else 9 for u in range(n)]
    rem = [t-len(s) for t,s in zip(targets,H.star)]
    if min(rem) < 0:
        return
    edges = [(H.v[2*e],H.v[2*e+1]) for e in range(m)]
    cuts = []
    for mask in range(1,1<<n):
        if (mask>>root)&1:
            continue
        cut = [e for e,(u,v) in enumerate(edges) if ((mask>>u)^(mask>>v))&1]
        need = 9 if mask.bit_count()%2 else 3
        if len(cut) < need and mask.bit_count() not in (1,n-1):
            cuts.append((cut,need))
    remaining,steps = set(range(n)),[]
    while remaining:
        choices = []
        for u in remaining:
            s = [(d//2,H.v[d^1]) for d in H.star[u] if H.v[d^1] in remaining]
            choices.append((comb(rem[u]+len(s)-1,len(s)-1) if s else 0,u,s))
        _,u,s = min(choices)
        steps.append((u,s))
        remaining.remove(u)
    w = [1]*m
    def visit(i):
        if i == n:
            if any(sum(w[e] for e in s)<need for s,need in cuts):
                return
            if others:
                key = tuple(w[e] for e in E0)
                if any(tuple(w[e] for e in E)<key for E in others):
                    return
            yield tuple(w)
            return
        u,s = steps[i]
        for c in comps(rem[u],len(s)):
            ok = True
            for (e,v),x in zip(s,c):
                rem[v] -= x
                w[e] = 1+x
                if rem[v]<0:
                    ok = False
            if ok:
                yield from visit(i+1)
            for (e,v),x in zip(s,c):
                rem[v] += x
    yield from visit(0)

def walk_table(adj):
    n = len(adj)
    rows = [tuple(1<<i for i in range(n))]
    for L in range(1,10):
        row = []
        for mask in rows[-1]:
            a = 0
            while mask:
                bit = mask & -mask
                a |= adj[bit.bit_length()-1]
                mask -= bit
            row.append(a)
        rows.append(tuple(row))
    return rows

triples = [x for x in range(128) if x.bit_count()==3]
c7 = walk_table([(1<<((i-1)%7))|(1<<((i+1)%7)) for i in range(7)])
kg = walk_table([sum(1<<j for j,y in enumerate(triples) if not x&y) for x in triples])
# Nodes i of C7 are triples consisting of 3i,3i+1,3i+2 modulo 7.
ix = [triples.index(sum(1<<((3*i+j)%7) for j in range(3))) for i in range(7)]
states = [(0,1,0,1),(0,1,2,1),(0,1,0,6)]

def extends(H,root,w,state,table):
    ncol = len(table[0])
    allbits = (1<<ncol)-1
    nf = len(H.faces)
    dom = [allbits]*nf
    pos = 0
    for d in H.star[root]:
        c = state[pos]
        dom[H.fid[d]] &= 1<<(c if ncol==7 else ix[c])
        pos += w[d//2]
    assert pos == 4
    con = [[] for _ in dom]
    for e,L in enumerate(w):
        a,b = H.fid[2*e:2*e+2]
        row = table[L]
        if row[0] != allbits:
            con[a].append((b,row))
            con[b].append((a,row))
    def solve(D,active):
        while active:
            a = active.pop()
            if not D[a]:
                return False
            for b,row in con[a]:
                mask,allow = D[a],0
                while mask:
                    bit = mask & -mask
                    allow |= row[bit.bit_length()-1]
                    if D[b]&~allow == 0:
                        break
                    mask -= bit
                else:
                    new = D[b]&allow
                    if not new:
                        return False
                    if new != D[b]:
                        D[b] = new
                        active.append(b)
        sel = min((i for i in range(nf) if D[i].bit_count()>1 and con[i]),
                  key=lambda i:(D[i].bit_count(),-len(con[i])),default=-1)
        if sel<0:
            return True
        mask = D[sel]
        while mask:
            bit = mask & -mask
            D1 = D.copy()
            D1[sel] = bit
            if solve(D1,[sel]):
                return True
            mask -= bit
        return False
    return solve(dom,list(range(nf)))

def examine(N, maps=None):
    tally = Counter()
    failures = []
    for H in (cores(N) if maps is None else maps):
        tally['cores'] += 1
        for root,E0,others in roots(H):
            tally['marked_cores'] += 1
            for w in weights(H,root,E0,others):
                tally['disks'] += 1
                for j,state in enumerate(states):
                    if extends(H,root,w,state,c7):
                        tally['C7_'+str(j)] += 1
                    elif extends(H,root,w,state,kg):
                        tally['KG_only_'+str(j)] += 1
                    else:
                        tally['failure_'+str(j)] += 1
                        failures.append((H.faces,root,w,j))
    return dict(tally),failures
'''
(wd/"disk.py").write_text(src)
import sys
sys.path.insert(0,str(wd))
import disk
print("Workspace:", wd, flush=True)
counts, failures = disk.examine(5)
print("Four interior nonagons:", counts)
print("Failed states:", failures[:3])
```
