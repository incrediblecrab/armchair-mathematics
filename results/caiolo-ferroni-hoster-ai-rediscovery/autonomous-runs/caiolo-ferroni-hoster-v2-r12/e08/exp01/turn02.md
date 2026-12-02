```python
from math import comb
from functools import cache
from itertools import combinations
from collections import Counter

def add(out,p,m):
    for i,v in enumerate(p):
        out[i] += m*v

@cache
def ones(p,j):
    out = [0]*(len(p)+j)
    for k in range(j+1):
        for i,v in enumerate(p):
            out[k+i] += v
    return tuple(out)

@cache
def boolean(k):
    if not k:
        return (1,)
    out = [0]*(k+1)
    for i in range(k):
        j = k-i
        add(out,ones(boolean(i),j),(-1)**(j+1)*comb(k,i))
    return tuple(out)

@cache
def whole(a,s,h):
    out = [0]*(a+h+1)
    for i in range(a):
        for l in range(h+1):
            j = a+h-i-l
            add(out,ones(boolean(i+l),j),(-1)**(j+1)*comb(s,i)*comb(h,l))
    for l in range(h):
        j = h-l
        add(out,ones(whole(a,s,l),j),(-1)**(j+1)*comb(h,l))
    return tuple(out)

@cache
def term(r,p):
    j = r+1-len(p)
    return tuple((-1)**(j+1)*v for v in ones(p,j-1))

def getq(H):
    D = len(H)-1
    assert H == H[::-1]
    g = []
    for i in range(D//2+1):
        g.append(H[i]-sum(v*comb(D-2*k,i-k) for k,v in enumerate(g)))
    return tuple(g)

def uniform(r,n):
    H = [0]*r
    for i in range(r):
        add(H,term(r,boolean(i)),comb(n,i))
    return getq(H)

def change(r,n,a,e):
    s = a+e
    H = [0]*r
    for h in range(r-a):
        m = comb(n-s,h)
        add(H,term(r,whole(a,s,h)),m)
        for i in range(a,min(s,r-1-h)+1):
            add(H,term(r,boolean(i+h)),-m*comb(s,i))
    return getq(H)

def signvec(q,cuts):
    out = [q[0]]
    d = len(q)-1
    for i,c in enumerate(cuts):
        v = 0
        for w in q:
            v = c*v+w
        out.append((-1)**(d-1-i)*v)
    return out+[q[-1]]

# For k blocks, T=sum caps and U=sum excesses (size minus cap).
# With t_x their membership multiplicities,
# sum_x binom(t_x,2) <= (k-1)T-binom(k,2)r.
# Also binom(t_x,2) >= j*t_x-binom(j+1,2) for every integer j.
@cache
def max_total_excess(r,n,k,T):
    P = (k-1)*T-comb(k,2)*r
    return min((P+comb(j+1,2)*n)//j-T for j in range(1,k))

def certificate(r,n,u,weights,higher):
    m = n-r
    pref, records = {}, {}
    for a in range(1,r):
        best = 0
        rec = []
        for e in range(1,m):
            w = weights[a,e]
            if w < best:
                best = w
                rec.append(e)
            pref[a,e] = best
            records[a,e] = tuple(rec)
    stats = [0,0]
    def branch(sel,subsets,opts,v):
        stats[0] += 1
        if v <= 0:
            return v,sel
        live = sorted((pref[a,L],a,L) for a,L in opts if pref[a,L]<0)
        lb = v+sum(z[0] for z in live)
        if lb>0:
            stats[1] += 1
            return lb,None
        _,a,L = live[0]
        rest = [(b,K) for _,b,K in live[1:]]
        bounds = []
        for e in reversed(records[a,L]):
            newsets = [(k+1,T+a,U+e) for k,T,U in subsets]
            newopts = []
            for b,K in rest:
                if a+b<r:
                    continue
                K = min(K,m-e)
                if higher:
                    for k,T,U in newsets:
                        if k>1:
                            K = min(K,max_total_excess(r,n,k+1,T+b)-U)
                if K>=1:
                    newopts.append((b,K))
            value,wit = branch(sel+((a,e),),subsets+newsets,newopts,v+weights[a,e])
            if wit is not None:
                return value,wit
            bounds.append(value)
        value,wit = branch(sel,subsets,rest,v)
        return min(bounds+[value]),wit
    value,wit = branch((),[(0,0,0)],[(a,m-1) for a in range(1,r)],u)
    return value,wit,stats

for r,cuts in [(7,(-23,-2)),(9,(-89,-7,-1)),(11,(-347,-20,-4,-1))]:
    d = (r-1)//2
    lows = [None]*(d+1)
    failures = Counter()
    moment_needed = Counter()
    examples = {}
    profiles = Counter()
    visits = [0,0]
    for n in range(r+3,4*r+1):
        m,h = n-r,(n-r)//2
        for k in range(r):
            sets = sum(k<2 or A[0]+A[1]>=r for A in combinations(range(1,r),k))
            if sets:
                num = 1 if k==0 else h**k+k*sum((m-e)**(k-1) for e in range(h+1,m))
                profiles[k] += sets*num
        uq = uniform(r,n)
        u = signvec(uq,cuts)
        delta = {(a,e):change(r,n,a,e) for a in range(1,r) for e in range(1,m)}
        vectors = {key:signvec(q,cuts) for key,q in delta.items()}
        for i in range(d+1):
            w = {key:v[i] for key,v in vectors.items()}
            value,wit,stats = certificate(r,n,u[i],w,False)
            visits[0] += stats[0]
            if wit is not None:
                moment_needed[i] += 1
                value,wit,stats = certificate(r,n,u[i],w,True)
                visits[1] += stats[0]
            if wit is None:
                assert value>0
                lows[i] = value if lows[i] is None else min(value,lows[i])
            else:
                failures[i] += 1
                q = tuple(uq[j]+sum(delta[key][j] for key in wit) for j in range(d+1))
                assert signvec(q,cuts)[i] <= 0
                examples.setdefault(i,(n,tuple(sorted(wit)),q,signvec(q,cuts)[i]))
    print("RANK",r,"cuts",cuts,"pair-compatible profile counts by #blocks",dict(profiles),
          "including empty",sum(profiles.values()),flush=True)
    print("coverage: coordinate 0=LC, interior=signed cut, last=constant;",
          "n needing higher moment constraints",dict(moment_needed),
          "unresolved n by coordinate",dict(failures),"positive certificate lower bounds in resolved n",lows,
          "branch nodes, pair/moment",visits,flush=True)
    for i,item in examples.items():
        print("RELAXATION ONLY",i,"n, (cap,excess) family, Q, signed value",item,flush=True)
```
