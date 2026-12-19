```python
from math import comb
from time import monotonic
from collections import Counter

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def geometry(kind):
    if isinstance(kind,tuple):
        c = sum(kind)
        blocks = [((1<<s)-1) << sum(kind[:i]) for i,s in enumerate(kind)]
        key = lambda B: tuple((B&b).bit_count() for b in blocks)
    else:
        c = 6 if kind.startswith("C6") else 7
        if kind == "Fano-full":
            perms = [tuple(((x if i&1 else 0) ^ (y if i&2 else 0) ^
                            (z if i&4 else 0))-1 for i in range(1,8))
                     for x in range(1,8) for y in range(1,8) if x!=y
                     for z in range(1,8) if z not in (x,y,x^y)]
        else:
            ss = (1,-1) if kind=="C6-dihedral" else (1,)
            perms = [tuple((a+s*i)%c for i in range(c)) for a in range(c) for s in ss]
        key = lambda B: min(sum(1<<p[i] for i in range(c) if B>>i&1) for p in perms)
    groups = {}
    for B in range(1<<c):
        groups.setdefault(key(B),[]).append(B)
    O = list(groups.values())
    reps = [o[0] for o in O]
    patterns = [[{b&I for b in o} for o in O] for I in reps]
    dims = [max(I.bit_count() for I,p in zip(reps,patterns)
                if len(p[i])==1<<I.bit_count()) for i in range(len(O))]
    le = [[any(B&D==B for B in o) for D in reps] for o in O]
    return c,O,reps,patterns,dims,le

def kernel(geo,m,d):
    c,O,R,pat,dims,le = geo
    L,K = len(O),d+1
    rr = [sorted((r for r in range(m+1) if v+min(r,m-r)<=d),
                 key=lambda r:(min(r,m-r),-r),reverse=True) for v in dims]
    vs = [(i,r) for i in range(L) for r in rr[i]]
    idx = {v:t for t,v in enumerate(vs)}
    ids = [[idx[i,r] for r in rs] for i,rs in enumerate(rr)]
    orbmask = [sum(1<<t for t in ts) for ts in ids]
    covers = [0]*len(vs)
    fill = guards = off = 0
    for I,pats in zip(R,pat):
        k = K-I.bit_count()
        if not 0<=k<=m:
            continue
        windows = [sum(1<<t for t,(_,r) in enumerate(vs) if j<=r<=j+m-k)
                   for j in range(k+1)]
        cuts = set()
        P = I
        while True:
            allowed = sum(om for om,pp in zip(orbmask,pats) if P in pp)
            cuts.update(allowed & w for w in windows)
            if P==0:
                break
            P = (P-1)&I
        if 0 in cuts:
            continue
        keep = []
        for mask in sorted(cuts,key=int.bit_count):
            if any(u&mask==u for u in keep):
                continue
            keep.append(mask)
            while mask:
                b = mask&-mask
                covers[b.bit_length()-1] |= 1<<off
                mask ^= b
            fill |= 1<<off
            off += 1
        guards |= 1<<off
        off += 1
    def ok(missing):
        return (missing+fill)&guards==guards
    comp = []
    for t,(i,r) in enumerate(vs):
        comp.append([sum(1<<a for a,s in enumerate(rs)
                         if i!=j and not (le[i][j] and r<=s or le[j][i] and s<=r)
                         and ok(fill & ~(covers[t]|covers[ids[j][a]])))
                     for j,rs in enumerate(rr)])
    starts = [[sum(1<<a for a,r in enumerate(rs) if j is None or not j<=r<=j+m-K)
               for rs in rr] for j in (range(K//2+1) if K<=m else [None])]
    return vs,rr,ids,covers,fill,ok,comp,starts

def decide(geo,m,d,ker,t,stop):
    c,O,R,_,_,_ = geo
    vs,rr,ids,covers,fill,ok,comp,starts = ker
    bound = C(m+c,d-t)
    # At t=0 this is the actual mass. At m=2d+1 and t>0 this
    # is the coefficient of binom(u,t) when the tail grows by u.
    w = [len(O[i])*C(m,min(r,m-r)-t) for i,r in vs]
    live = [sum(1<<a for a,v in enumerate(row) if w[v]) for row in ids]
    roww = [[w[v] for v in row] for row in ids]
    assert all(row==sorted(row,reverse=True) for row in roww)
    trail = []
    nodes = 0
    class Hit(Exception): pass
    class Limit(Exception): pass
    def dfs(dom,miss,M):
        nonlocal nodes
        nodes += 1
        if nodes%2048==0 and monotonic()>stop:
            raise Limit
        if M>bound:
            raise Hit
        upper,best,pick = M,(-1,-1),-1
        for i,bits in enumerate(dom):
            if bits:
                v = roww[i][(bits&-bits).bit_length()-1]
                upper += v
                key = (v,-bits.bit_count())
                if key>best:
                    best,pick = key,i
        if upper<=bound:
            return
        bits = dom[pick]
        while bits:
            b = bits&-bits
            bits ^= b
            v = ids[pick][b.bit_length()-1]
            new = miss & ~covers[v]
            if ok(new):
                trail.append(v)
                dfs([a&b for a,b in zip(dom,comp[v])],new,M+w[v])
                trail.pop()
        dom[pick]=0
        dfs(dom,miss,M)
    try:
        for start in starts:
            dfs([a&b for a,b in zip(start,live)],fill,0)
        return "closed",nodes
    except Hit:
        print("EXCESS",("ACTUAL MASS" if not t else "COEFFICIENT ONLY"),
              "c,m,d,t",c,m,d,t,"value",sum(w[v] for v in trail),"bound",bound,
              "assignment",[(R[vs[v][0]],vs[v][1]) for v in trail],flush=True)
        return "excess",nodes
    except Limit:
        return "timeout",nodes

# For m>=m0=2d+1 each individually usable rank is i or m-i, 0<=i<=d.
# For k<=d+1 tested tail points and j ones, a low rank i works iff j<=i,
# and a high rank m-i works iff k-j<=i. All comparisons are stable too.
# Thus the very same assignments are feasible for all m>=m0. Their masses
# are sums of C(m,i). By Vandermonde, checking every coefficient at m0
# proves the bound for all m0+u, not just for the finite sweep.
kinds = ["C6-dihedral","Fano-full","C6-cyclic","Fano-cyclic",
         (4,0,3),(3,1,2),(2,2,1),(1,3,0)]
geos = {k:geometry(k) for k in kinds}
end = monotonic()+255
summary = []
for d in range(4,11):
    for kind in kinds:
        if monotonic()>end:
            break
        geo = geos[kind]
        c = geo[0]
        m0 = 2*d+1
        lo = max(0,2*d+2-c)
        closed = Counter()
        exceptions = []
        nodes = 0
        for m in range(lo,m0+1):
            if monotonic()>end:
                exceptions.append(("global-time",m))
                break
            ker = kernel(geo,m,d)
            for t in (range(d+1) if m==m0 else [0]):
                result,num = decide(geo,m,d,ker,t,min(end,monotonic()+3.0))
                nodes += num
                if result!="closed":
                    exceptions.append((m,t,result))
                else:
                    closed["coeff" if m==m0 else "finite"] += 1
        complete = not exceptions
        summary.append((d,kind,complete))
        print("d,group",d,kind,"finite tail sizes",f"{lo}..{m0-1}",
              "closed",dict(closed),"nodes",nodes,
              "ALL n>=2d" if complete else ("unresolved "+str(exceptions)),flush=True)
    if monotonic()>end:
        break
print("fully settled (d,group) pairs:",sum(x[2] for x in summary),"of",len(summary))
```
