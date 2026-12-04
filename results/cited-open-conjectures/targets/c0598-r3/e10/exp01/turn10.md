```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic

# Remaining (3,cap-2), partition 1+1+1: keep the three independent
# anchors and all six outsiders seeing them. Compute the exact allowable
# trace of each opposite anchor b AND its mandatory private representative
# x_b on these nine marks. Other outsiders are not assumed absent.
# This stage is also valid at other orders with the same marked structure.
start = monotonic()
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m -= t

def addvertex(G,m):
    t = 1<<len(G)
    return tuple(g | (t if m>>i&1 else 0) for i,g in enumerate(G))+(m,)

def p6(G):
    full=(1<<len(G))-1
    def ext(v,allowed,left):
        moves=allowed&G[v]
        if left==1: return bool(moves)
        rest=allowed&~G[v]
        return any(ext(w,rest,left-1) for w in bits(moves))
    return any(ext(i,full^(1<<i),5) for i in range(len(G)))

# Faster exact one-vertex extension oracle. For an old induced P5, an
# endpoint attachment can complete P6. For an internal new vertex the old
# five marks form two anticomplete paths; precompute EVERY allowed trace
# making a P6 on each old five-set, including both internal positions.
def order_masks():
    out={}
    for path in permutations(range(6)):
        if path[0]>path[-1]: continue
        es={tuple(sorted(ij)) for ij in zip(path,path[1:])}
        sig=sum(1<<i for i,ij in enumerate(combinations(range(5),2)) if ij in es)
        tr=sum(1<<i for i in range(5) if (i,5) in es)
        out.setdefault(sig,set()).add(tr)
    return out
bad=order_masks()
@lru_cache(None)
def tables(n):
    rows=[]
    for vs in combinations(range(n),5):
        scatter=[sum(1<<vs[i] for i in bits(m)) for m in range(32)]
        rows.append((tuple((u,1<<v) for u,v in combinations(vs,2)),scatter))
    return rows

def restrictions(G):
    out=[]
    for es,sc in tables(len(G)):
        sig=sum(1<<k for k,(u,v) in enumerate(es) if G[u]&v)
        ts=bad.get(sig)
        if ts: out.append((sc[31],{sc[t] for t in ts}))
    return out
def admiss(m,forbid):
    return not any((m&mask) in ls for mask,ls in forbid)

pairs=tuple(combinations(range(6),2))
ren=[]
for s in permutations(range(3)):
    perm=s+tuple(i+3 for i in s)
    ren.append(tuple(pairs.index(tuple(sorted((perm[i],perm[j])))) for i,j in pairs))
def canon(mask):
    return all(sum(1<<v[j] for j in bits(mask))>=mask for v in ren)
def options(G,i):
    # i=0..5 indexes the outsiders x0,x1,x2,f0,f1,f2. Each necessary
    # escape x-y-z must use exactly one vertex of each rival A color.
    h=i+3
    return {(1<<y)|(1<<z) for y,z in permutations(range(3,9),2)
            if len({i%3,(y-3)%3,(z-3)%3})==3 and
            G[h]>>y&1 and G[y]>>z&1 and not G[h]>>z&1}

cores=[]
C=Counter()
for m in range(1<<15):
    if not canon(m): continue
    C['orbits']+=1
    g=[0]*9
    for i in range(6):
        a=i%3; j=i+3
        g[j]|=1<<a; g[a]|=1<<j
    for k in bits(m):
        i,j=pairs[k]; i+=3; j+=3
        g[i]|=1<<j; g[j]|=1<<i
    G=tuple(g)
    opt=tuple(options(G,i) for i in range(6))
    if not all(opt[:3]): continue
    C['mandatory escapes']+=1
    if p6(G): continue
    C['P6-free cores']+=1
    forb=restrictions(G)
    btypes=[]
    for t in range(8):
        b=7|(t<<6)
        if not admiss(b,forb): continue
        H=addvertex(G,b)
        assert not p6(H)
        F=restrictions(H)
        traces=[s for s in range(64) if admiss(1<<9|s<<3,F)]
        if traces: btypes.append((t,traces))
    if not btypes: continue
    C['admits opposite private pair']+=1
    cores.append((m,G,opt,btypes))
print("one-pair extension census",dict(C),"elapsed",round(monotonic()-start,2),flush=True)

# Pack q opposite private pairs with all degree capacities on the core.
# Overestimate: do NOT yet require edges between different pairs to be
# extendible. Use only inclusion-minimal x_b traces for the same b trace:
# fewer charged degrees cannot spoil this relaxation. Check all mandatory
# escape paths against the actual union of b-types: one b must miss both
# reply vertices; an f_i missed by every b is also private and needs this.
for q in (5,6,7):
    cap=q+2
    count=Counter(); survivors=[]
    for m,G,opt,bt in cores:
        room=tuple(cap-G[j].bit_count() for j in range(3,9))
        types=[]
        for t,ts in bt:
            for s in ts:
                if any(z!=s and z&s==z for z in ts): continue
                costs=tuple(((s>>j)&1)+((t>>(j-3))&1 if j>=3 else 0) for j in range(6))
                if all(k<=r for k,r in zip(costs,room)):
                    types.append((t,s,costs))
        if not types:
            count['no capacity for one pair']+=1
            continue
        types.sort(key=lambda t:(sum(t[2]),t[:2]))
        @lru_cache(None)
        def pack(i,left,room,used):
            if not left:
                active=list(bits(used))
                return all((j>=3 and any(t>>(j-3)&1 for t in active))
                           or any(not ((t<<6)&h) for t in active for h in opt[j])
                           for j in range(6))
            for z in range(i,len(types)):
                t,s,c=types[z]
                if all(a<=b for a,b in zip(c,room)):
                    if pack(z,left-1,tuple(b-a for a,b in zip(c,room)),used|1<<t):
                        return True
            return False
        yes=pack(0,q,room,0)
        pack.cache_clear()
        if yes:
            count['packed relaxation']+=1
            survivors.append(m)
        else: count['packing impossible']+=1
    print("q,cap",q,cap,"packing",dict(count),"surviving core masks",survivors[:160],
          "total",len(survivors),flush=True)
```
