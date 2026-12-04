```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations
from collections import Counter
from functools import lru_cache

# l outsiders, r=l+4 shared vertices. The intact overlap has at most
# (5*r-15)-(r-6)=4*r-9 edges: x is universal in A but has degree 5 in B.
# Thus edges outside the intact union cost at most 4*l+3.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def mask(S): return sum(1<<u for u in S)
def edge(u,v): return (min(u,v),max(u,v))

# First take the entire slice in which every outsider has >=4 core links.
# No outsider can center after one addition: its degree before addition
# is <=4*l+3-4*(l-1)=7. A repaired outside-outside edge lies on the path.
# When l<=6 its component in O+e must contain a vertex with >4 core
# links to leave O, as four links are consumed by the centers.
for l in range(4,8):
    counts=Counter()
    for surplus in range(4):
        for increments in cwr(range(4),l):
            if sum(increments)!=surplus: continue
            for g in range(4-surplus):
                for E in cb(tuple(cb(range(l),2)),g):
                    o=[0]*l
                    for u,v in E:
                        o[u]|=1<<v; o[v]|=1<<u
                    if any(4+d+o[u].bit_count()<5 for u,d in enumerate(increments)): continue
                    counts["degree-feasible"]+=1
                    exits=mask(i for i,d in enumerate(increments) if d)
                    for u,v in cb(range(l),2):
                        if o[u]>>v&1: continue
                        comp=(1<<u)|(1<<v)
                        while True:
                            old=comp
                            for w in bits(old): comp|=o[w]
                            if old==comp: break
                        if comp.bit_count()<7 and not comp&exits: break
                    else:
                        counts["path-feasible"]+=1
                        counts[increments,g]+=1
    print("high-link outsider shapes", l, dict(counts), flush=True)

# For l=4 also test low links in a relaxation where the core is complete.
# Fix low outsider 0 and its d<=3 core neighbors, and assign the links of
# the other outsiders on these d vertices. On the other 14-d vertices use
# exact common-K4 tests for the nonedges to 0; their links are multisets
# of three-bit types. Impose delta>=5 and the 19-edge budget.
from itertools import product
low=Counter()
for g in range(7):
    for OE in cb(tuple(cb(range(4),2)),g):
        o=[0]*4
        for u,v in OE: o[u]|=1<<v; o[v]|=1<<u
        for d in range(4):
            if d+o[0].bit_count()<5: continue
            for cols in cwr(range(8),d):
                base=g+d+sum(c.bit_count() for c in cols)
                if base+14-d>19: continue
                types=[]
                for c in range(1,8):
                    outside=(c<<1)&o[0]
                    for t in range(1,4):
                        ok=False
                        for T in cb(tuple(bits(outside)),t):
                            tm=mask(T)
                            if all((o[u]|1<<u)&tm==tm for u in T) and sum(
                                    ((p<<1)&tm)==tm for p in cols)>=4-t:
                                ok=True; break
                        if ok: types.append(c); break
                for other in cwr(types,14-d):
                    if base+sum(c.bit_count() for c in other)>19: continue
                    if all(o[u].bit_count()+sum((c>>(u-1))&1 for c in cols+other)>=5
                           for u in (1,2,3)):
                        low["surviving incidence multisets"]+=1
print("low-link l=4 complete-core relaxation:",sum(low.values()),flush=True)

# Exact remaining high-link shapes have l=4 and cost 19. They require
# t=23, distinct exclusive defects, and no discretionary core edge.
def target(C,P):
    return set(cb(sorted(C),2))|{edge(c,p) for c in C for p in P}|{edge(u,v) for u,v in zip(P,P[1:])}
A=target(range(4),range(4,11))
V=tuple(range(14)); ALL=(1<<14)-1

def placements():
    seen=set()
    perms=[dict(zip((1,2,3),p)) for p in permutations((1,2,3))]
    for P in cb(range(4,11),4):
        if P>tuple(sorted(14-v for v in P)): continue
        I=(1,2,3)+P; S={0,*I}
        if sum(u in S and v in S for u,v in A)<25: continue
        for b in (3,4):
            for SC in cb(I,b):
                J=tuple(v for v in I if v not in SC)
                for slots in permutations(range(1,7),len(J)):
                    new=iter(range(11,14))
                    C=SC+tuple(next(new) for _ in range(4-b))
                    D=dict(zip(slots,J))
                    Q=(0,)+tuple(D[p] if p in D else next(new) for p in range(1,7))
                    B=target(C,Q)
                    if len(A&B)!=23: continue
                    key=min((tuple(sorted(m.get(v,v) for v in C)),tuple(m.get(v,v) for v in Q)) for m in perms)
                    if key not in seen:
                        seen.add(key); yield B

def adj(E):
    a=[0]*14
    for u,v in E: a[u]|=1<<v; a[v]|=1<<u
    return a

def centers(a,extra,minimum):
    hi=[u for u in range(len(a)) if a[u].bit_count()+extra>=10]
    for C in cb(hi,4):
        m=mask(C)
        if any((a[u]|1<<u)&m!=m for u in C): continue
        W=a[C[0]]&a[C[1]]&a[C[2]]&a[C[3]]
        if W.bit_count()>=minimum: yield C,m,W

def hasH(a):
    def path(v,remain,n):
        return not n or any(path(w,remain^(1<<w),n-1) for w in bits(a[v]&remain))
    return any(any(path(w,W^(1<<w),6) for w in bits(W)) for _,_,W in centers(a,0,7))

def packed(pred):
    return int.from_bytes(bytes(sum(pred(8*j+i)<<i for i in range(8)) for j in range(2048)),'little')
single=[packed(lambda m:(m>>u)&1) for u in V]
sizes={d:packed(lambda m:m.bit_count()==d) for d in (4,5)}
@lru_cache(None)
def sup(m):
    if not m: return (1<<(1<<14))-1
    b=m&-m
    return single[b.bit_length()-1]&sup(m-b)

def pools(a):
    opt=single[:]; full=0
    for C,m,W in centers(a,4,3):
        f=sup(m); full|=f
        for u in C: opt[u]|=sup(m^(1<<u))
        for u in bits(W): opt[u]|=f
    for f in opt: full&=f
    return list(bits(full&sizes[4])),list(bits(full&sizes[5]))

def assignments(a):
    fours,fives=pools(a)
    for i,c in enumerate(fours):
        ys=[y for y in fives if y&c==c]
        for y in ys: yield (c,c,c,y),((0,1),(2,3))
        for d in fours[i:]:
            for y,z in cwr((y for y in ys if y&d==d),2):
                yield (c,d,y,z),((0,1),)

stats=Counter(); ex=None
for B in placements():
    stats["placements"]+=1
    U=A|B
    if next(assignments(adj(U)),None) is None: continue
    stats["intact placements passing"]+=1
    for e in A-B:
        for f in B-A:
            stats["defect pairs"]+=1
            base=adj(U-{e,f})
            if hasH(base): continue
            stats["target-free cores"]+=1
            for links,oe in assignments(base):
                stats["projected assignments"]+=1
                common=links[0]&links[1]&links[2]&links[3]
                if any(base[u].bit_count()==13 for u in bits(common)): continue
                stats["without universal"]+=1
                a=base[:]+list(links)
                for i,L in enumerate(links,14):
                    for u in bits(L): a[u]|=1<<i
                for u,v in oe:
                    a[14+u]|=1<<(14+v); a[14+v]|=1<<(14+u)
                assert sum(m.bit_count() for m in a)==148
                if hasH(a): continue
                stats["target-free hosts"]+=1
                for u,v in cb(range(18),2):
                    if a[u]>>v&1: continue
                    a[u]^=1<<v; a[v]^=1<<u
                    ok=hasH(a)
                    a[u]^=1<<v; a[v]^=1<<u
                    if not ok: break
                else:
                    stats["saturated"]+=1
                    if ex is None: ex=[(u,v) for u,v in cb(range(18),2) if a[u]>>v&1]
print("r=8",dict(stats),"certificate",ex)
```
