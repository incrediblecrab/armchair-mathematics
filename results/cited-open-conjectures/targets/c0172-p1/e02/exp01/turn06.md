```python
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import prod
from time import monotonic
import networkx as nx
import numpy as np

# A parity obstruction must survive every way of extending a coloring over U.
# Test all connected uncovered components of order 7, including every capped
# exterior-degree profile, regardless of the size or shape of the two-hole frame.

def vertices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def link_bounds(A,v):
    # N(v) contains a spanning path in a simple-boundary triangulated disk.
    # In a proposed order of internal neighbors, each missing consecutive edge
    # requires an exterior neighbor between its ends. Both ends must have
    # positive exterior degree. Compute the least possible number of exterior
    # neighbors; actual identities and exterior-exterior nonedges are relaxed.
    N = tuple(vertices(A[v]))
    need = {}
    internal_path = False
    def add(mask,k):
        need[mask] = min(k,need.get(mask,100))
    for p in permutations(N):
        bad = [(a,b) for a,b in zip(p,p[1:]) if not A[a]>>b&1]
        if bad:
            add(sum(1<<w for w in set(x for e in bad for x in e)),len(bad))
        else:
            internal_path = True
            add(1<<p[0],1)
            add(1<<p[-1],1)
            for a,b in zip(p,p[1:]):
                add((1<<a)|(1<<b),1)
    lb = {}
    m = A[v]
    while True:
        lb[m] = min((k for mask,k in need.items() if mask&m==mask),default=100)
        if not m:
            break
        m = (m-1)&A[v]
    return internal_path,lb

@lru_cache(None)
def options(s,h,b,t):
    idx = np.arange(4**s,dtype=np.uint32)
    seen = np.zeros(len(idx),dtype=np.uint8)
    for i in vertices(h):
        seen |= (1<<((idx>>(2*i))&3)).astype(np.uint8)
    pc = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
    return tuple(int.from_bytes(np.packbits(pc[seen|p]>=t,bitorder="little").tobytes(),"little")
                 for p in range(16) if p.bit_count()==b)

@lru_cache(maxsize=90000)
def palette_test(rows):
    if not rows:
        return True
    # Late variables private to a row can be assigned distinct missing colors
    # after all shared variables. Remove them exactly, not heuristically.
    used = repeated = 0
    for h,b,t in rows:
        repeated |= h&used
        used |= h
    reduced = []
    for h,b,t in rows:
        t -= (h&~repeated).bit_count()
        h &= repeated
        if t>b:
            if h.bit_count()+b<t:
                return False
            reduced.append((h,b,t))
    if len(reduced)!=len(rows) or used!=repeated:
        return palette_test(tuple(sorted(reduced)))
    group = rows[0][0]
    while True:
        more = group
        for h,b,t in rows:
            if group&h:
                more |= h
        if more==group:
            break
        group = more
    if group!=used:
        return (palette_test(tuple(row for row in rows if row[0]&group)) and
                palette_test(tuple(row for row in rows if not row[0]&group)))
    pos = tuple(vertices(used))
    opts = [options(len(pos),sum(1<<i for i,v in enumerate(pos) if h>>v&1),b,t)
            for h,b,t in rows]
    opts.sort(key=lambda a:(min(x.bit_count() for x in a),-len(a)))
    states = {opts[0][0]}  # the first palette is free up to global color permutation
    for domain in opts[1:]:
        states = {x&y for x in states for y in domain}
        if 0 in states:
            return False
    return 0 not in states

def choices(A):
    V = (1<<len(A))-1
    out = []
    for S in sorted(range(V+1),key=int.bit_count,reverse=True):
        data = []
        for v,N in enumerate(A):
            h,r = N&S,N&~S
            clique = int(bool(r))
            for w in vertices(r):
                q = r&A[w]
                if q:
                    clique = 2
                    if any(q&A[z] for z in vertices(q)):
                        clique = 3
                        break
            data.append((bool(S>>v&1),h,h.bit_count(),r.bit_count(),clique))
        out.append(data)
    return out

def coarse(Ds,e,t):
    for D in Ds:
        rows = []
        for (late,h,d,r,clique),k,need in zip(D,e,t):
            retained = r+k
            b = min(3,retained) if late else max(clique,int(retained>0),
                                                   2*int(retained>d+1))
            if b<need:
                if d+b<need:
                    break
                rows.append((h,b,need))
        else:
            if palette_test(tuple(sorted(rows))):
                return True
    return False

def parts(A,c):
    todo = A[c]
    result = []
    while todo:
        comp = todo&-todo
        while True:
            bigger = comp
            for w in vertices(comp):
                bigger |= A[w]&A[c]
            if bigger==comp:
                break
            comp = bigger
        result.append(comp)
        todo &= ~comp
    return result

def one_center(A,e,t,c):
    n = len(A)
    pos = [v for v in range(n) if v!=c]
    hh = [sum(1<<i for i,w in enumerate(pos) if N>>w&1) for N in A]
    K = parts(A,c)
    required = (1<<len(K))-1 if e[c] else 0
    tag = {w:1<<j for j,m in enumerate(K) for w in vertices(m)}
    for k in range(max(int(e[c]>0),2*int(e[c]>A[c].bit_count()+1)),min(3,e[c])+1):
        PC = (1<<(k+1))-2
        ps = [p for p in range(16) if p.bit_count()==k]
        base = options(n-1,hh[c],k,t[c])[ps.index(PC)]
        triv = 0
        domains = []
        for v in pos:
            near = v in tag
            b = min(3,e[v]+near)
            if b>=t[v]:
                if near and e[v]:
                    triv |= tag[v]
                continue
            ps = [p for p in range(16) if p.bit_count()==b]
            domains.append([(z,tag[v] if near and PC&p else 0)
                            for p,z in zip(ps,options(n-1,hh[v],b,t[v]))
                            if not near or p&1])
        states = {(base,triv)}
        for dom in domains:
            states = {(a&z,got|touch) for a,got in states for z,touch in dom}
        if any(not a and got&required==required for a,got in states):
            return False
    return True

def main():
    start = monotonic()
    atlas = nx.graph_atlas_g()
    for n in (5,6,7):
        cnt,fail = Counter(),Counter()
        examples = []
        complete = True
        for G in atlas:
            if len(G)!=n or not nx.is_connected(G) or not nx.check_planarity(G)[0]:
                continue
            if monotonic()-start>232:
                complete = False
                break
            A = tuple(sum(1<<w for w in G[v]) for v in range(n))
            Ds = choices(A)
            links = [link_bounds(A,v) for v in range(n)]
            cnt["shapes"] += 1
            shape = tuple(sorted(tuple(sorted(edge)) for edge in G.edges))
            # Each interval has fixed target and fixed exterior-attachment
            # status. The coarse certificate is monotone within that interval:
            # additional retained colors can be ignored in every palette.
            intervals = [((1,1),(2,3)) if N.bit_count()==1 else ((0,0),(1,3)) for N in A]
            for box in product(*intervals):
                positive = sum(1<<v for v,(lo,hi) in enumerate(box) if lo)
                if positive.bit_count()<2:
                    continue
                total = prod(hi-lo+1 for lo,hi in box)
                cnt["profiles"] += total
                lows,highs = [],[]
                for v,(lo,hi) in enumerate(box):
                    no_ext,bounds = links[v]
                    if not lo:
                        if not no_ext:
                            break
                    else:
                        need = bounds[positive&A[v]]
                        if need==100:
                            break
                        lo = max(lo,min(3,need))
                        if lo>hi:
                            break
                    lows.append(lo)
                    highs.append(hi)
                else:
                    remaining = prod(hi-lo+1 for lo,hi in zip(lows,highs))
                    cnt["link_feasible"] += remaining
                    t = tuple(min(3,N.bit_count()+k) for N,k in zip(A,lows))
                    if coarse(Ds,lows,t):
                        cnt["coarse"] += remaining
                        continue
                    good = []
                    for e in product(*(range(lo,hi+1) for lo,hi in zip(lows,highs))):
                        if any(all(a<=b for a,b in zip(old,e)) for old in good):
                            cnt["coarse"] += 1
                        elif tuple(lows)!=e and coarse(Ds,e,t):
                            cnt["coarse"] += 1
                            good.append(e)
                        elif any(one_center(A,e,t,c) for c in range(n)):
                            cnt["contact"] += 1
                        else:
                            cnt["unresolved"] += 1
                            fail[shape] += 1
                            if len(examples)<8:
                                examples.append((shape,e))
        assert cnt["link_feasible"]==cnt["coarse"]+cnt["contact"]+cnt["unresolved"]
        print("size",n,"complete",complete,dict(cnt),"unresolved shapes",fail.most_common(8),
              "examples",examples,"seconds",round(monotonic()-start,1),flush=True)
        if not complete:
            break
main()
```
