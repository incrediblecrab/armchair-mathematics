```python
from itertools import combinations, combinations_with_replacement, product
from collections import defaultdict, Counter
from random import Random
import numpy as np
from pysat.solvers import Solver

def edge(x,y): return (x,y) if x<y else (y,x)
def sides(t): return [edge(x,y) for x,y in combinations(t,2)]

def makepaths(lens):
    k=2
    P=[]
    for d in lens:
        P.append([0]+list(range(k,k+d-1))+[1])
        k+=d-1
    return P,k

def collar(w,n):
    t=(n,n+1,n+2)
    for a,b,c in combinations(range(len(w)),3):
        h=[t[0] if a<=i<b else t[1] if b<=i<c else t[2] for i in range(len(w))]
        used=defaultdict(set)
        F=[]
        for i,x in enumerate(w):
            z={h[i-1],h[i]}
            if used[x]&z: break
            used[x].update(z)
            F.append((x,w[(i+1)%len(w)],h[i]))
            if len(z)==2: F.append((x,h[i-1],h[i]))
        else:
            yield (a,b,c),F+[t],t

def insides(lens,leaf):
    P,k=makepaths(lens)
    W=[P[i]+P[i+1][-2:0:-1] for i in (0,1)]
    rim=P[2]+P[0][-2:0:-1]
    sites=[(j,i) for j in (0,1) for i in range(len(W[j]))] if leaf else [None]
    for site in sites:
        w=[p[:] for p in W]
        if site is not None:
            j,i=site
            w[j][i+1:i+1]=[k,w[j][i]]
        n=k+int(leaf)
        for (u,F,s),(v,H,t) in product(collar(w[0],n),collar(w[1],n+3)):
            yield (site,u,v),F+H,[s,t],rim,n+6

def strips(rim,start,q,pend,n):
    r=rim[start:]+rim[:start]
    w=r[:q+1]
    if pend is not None:
        w[pend+1:pend+1]=[n,w[pend]]
        n+=1
    t=(n,n+1,n+2)
    for a,b in combinations_with_replacement(range(len(w)),2):
        j=0
        used=defaultdict(set)
        F=[]
        for i,x in enumerate(w):
            h=j+int(a==i)+int(b==i)
            z=set(t[j:h+1])
            if used[x]&z: break
            used[x].update(z)
            while j<h:
                F.append((x,t[j],t[j+1]))
                j+=1
            if i+1<len(w): F.append((x,w[i+1],t[j]))
        else:
            yield (start,q,pend,a,b),F+[t],t,[r[0],t[0],t[2]]+r[q:]

def neighbors(F):
    A=[set() for _ in range(max(map(max,F))+1)]
    for t in F:
        for x,y in sides(t):
            A[x].add(y); A[y].add(x)
    return A

def flip(F,M,r):
    A=neighbors(F)
    n=len(A)
    S=F+[(n,x,r[i-1]) for i,x in enumerate(r)]
    assert len(set(tuple(sorted(t)) for t in S))==len(S)
    inc=defaultdict(list)
    link=[defaultdict(set) for _ in range(n+1)]
    for t in S:
        assert len(set(t))==3
        for j,x in enumerate(t):
            y,z=t[j-1],t[(j+1)%3]
            inc[edge(y,z)].append(x)
            link[x][y].add(z); link[x][z].add(y)
    assert n+1-len(inc)+len(S)==2
    for L in link:
        assert all(len(s)==2 for s in L.values())
        todo=[next(iter(L))]
        vis=set()
        while todo:
            x=todo.pop()
            if x not in vis:
                vis.add(x); todo.extend(L[x]-vis)
        assert len(vis)==len(L)
    eid={e:i+1 for i,e in enumerate(inc)}
    add=defaultdict(list)
    diag={}
    cnf=[]
    for e,(u,v) in inc.items():
        if u==v: cnf.append([-eid[e]])
        else:
            diag[e]=edge(u,v)
            add[diag[e]].append(eid[e])
    for t in S:
        cnf.extend([-eid[e],-eid[f]] for e,f in combinations(sides(t),2))
    k=len(eid)
    keep={}
    for e in sorted(set(inc)|set(add)):
        k+=1
        keep[e]=k
        lits=([-eid[e]] if e in inc else [])+add[e]
        cnf.append([-k]+lits)
        cnf.extend([k,-p] for p in lits)
    T=set().union(*M)
    for t in M:
        cnf.extend([keep[e]] for e in sides(t))
    for x,N in enumerate(A):
        if x in T: continue
        choices=[]
        for Q in combinations(sorted(N),min(len(N),3)):
            E=sides(Q)
            if all(e in keep for e in E):
                k+=1
                choices.append(k)
                cnf.extend([-k,keep[e]] for e in E)
        cnf.append(choices)
    with Solver(name='g3',bootstrap_with=cnf) as s:
        if not s.solve(): return False
        pos=set(s.get_model())
    sel={e for e,i in eid.items() if i in pos}
    new=(set(inc)-sel)|{diag[e] for e in sel}
    assert all(len(set(sides(t))&sel)<=1 for t in S)
    assert all(set(sides(t))<=new for t in M)
    assert all(x in T or any(set(sides(Q))<=new for Q in combinations(N,min(len(N),3)))
               for x,N in enumerate(A))
    return True

def actual(F,M):
    n=len(neighbors(F))
    H=[t for t in F if t not in M]
    for i,t in enumerate(M):
        H.extend((t[j-1],t[j],n+i) for j in range(3))
    return neighbors(H)

def plan(A,pins):
    free=set(range(len(A)))-pins
    scopes=[N-pins for N in A]
    order=[]
    peak=0
    while free:
        k,v,S=min((len(s),i,s) for i in free
                  for s in [set().union(*(t for t in scopes if i in t))])
        peak=max(k,peak)
        order.append(v); free.remove(v)
        scopes=[s for s in scopes if v not in s]+[S-{v}]
    return peak,order

def count(A,M):
    assert len(A)<32
    (width,order),t=min((plan(A,set(t)),t) for t in M)
    pins=dict(zip(t,(0,1,2)))
    extra=[]
    while width>9:
        (width,order),v=min((plan(A,set(pins)|set(extra)|{v}),v) for v in order)
        extra.append(v)
    pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
    bits=np.array([1,2,4,8],dtype=np.uint8)
    total=0
    for row in product(range(4),repeat=len(extra)):
        fixed={**pins,**dict(zip(extra,row))}
        fs=[]
        const=1
        for N in A:
            m=0
            for v in N&fixed.keys(): m|=1<<fixed[v]
            d=min(len(N),3)
            if m.bit_count()>=d: continue
            s=tuple(sorted(N-fixed.keys()))
            z=np.uint8(m)
            for i in range(len(s)):
                z=z|bits.reshape((1,)*i+(4,)+(1,)*(len(s)-i-1))
            fs.append((s,(pop[z]>=d).astype(np.uint64)))
        for v in order:
            B=[(s,a) for s,a in fs if v in s]
            if not B:
                const*=4
                continue
            fs=[(s,a) for s,a in fs if v not in s]
            S=tuple(sorted(set().union(*(s for s,a in B))))
            z=np.uint64(1)
            for s,a in B:
                z=z*a.reshape(tuple(4 if x in s else 1 for x in S))
            fs.append((tuple(x for x in S if x!=v),z.sum(axis=S.index(v),dtype=np.uint64)))
        for s,z in fs:
            assert not s
            const*=int(z)
        total+=const
    return 24*total

def direct(A,t):
    free=sorted(set(range(len(A)))-set(t))
    ans=prop=0
    witness=None
    for a in range(0,4**len(free),16384):
        u=np.arange(a,min(a+16384,4**len(free)),dtype=np.uint64)
        c=np.zeros((len(A),len(u)),dtype=np.uint8)
        for x,k in zip(t,range(3)): c[x]=k
        for j,x in enumerate(free): c[x]=(u>>(2*j))&3
        ok=np.ones(len(u),dtype=bool)
        proper=ok.copy()
        for x,N in enumerate(A):
            vals=c[sorted(N)]
            seen=sum(np.any(vals==k,axis=0).astype(np.uint8) for k in range(4))
            ok&=seen>=min(3,len(N))
            proper&=np.all(vals!=c[x],axis=0)
        ans+=int(ok.sum()); prop+=int((proper&ok).sum())
        if witness is None and np.any(ok):
            witness=''.join(map(str,c[:,np.flatnonzero(ok)[0]].tolist()))
    return 24*ans,24*prop,witness

def independent_zero(A):
    cnf=[]
    for x,N in enumerate(A):
        colors=[4*x+i+1 for i in range(4)]
        cnf.append(colors)
        cnf.extend([-u,-v] for u,v in combinations(colors,2))
        d=min(3,len(N))
        if d:
            for K in combinations(range(4),d-1):
                cnf.append([4*v+i+1 for v in N for i in range(4) if i not in K])
    with Solver(name='m22',bootstrap_with=cnf) as s:
        return not s.solve()

k,F,M,r,n=next(insides((1,2,3),False))
A=actual(F,M)
ans=direct(A,M[0])
assert ans[0]==count(A,M)==679776 and not flip(F,M,r)
print("Independent enumeration of first-run minimum: total, proper subset, witness",ans,flush=True)

rng=Random(140304)
stats=Counter()
minimum=None
maximum=0
for lens in [(1,2,2),(2,1,2),(2,2,2),(1,2,3),(2,1,3),(2,3,2),(2,2,3),(1,3,3)]:
    local=Counter()
    for innerleaf in (False,True):
        I=list(insides(lens,innerleaf))
        _,_,_,rim,n=I[0]
        groups=defaultdict(list)
        for start in range(len(rim)):
            for q in range(1,len(rim)):
                for pend in [None]+list(range(1,q)):
                    groups[q,rim[start]<2,pend is not None].extend(strips(rim,start,q,pend,n))
        for (q,hub,outerleaf),E in groups.items():
            for ix in rng.sample(range(len(I)*len(E)),min(3,len(I)*len(E))):
                i,j=divmod(ix,len(E))
                ki,F,M,r,_=I[i]
                ke,H,t,r=E[j]
                F=F+H; M=M+[t]
                typ=(int(innerleaf),int(outerleaf))
                local["tested",typ]+=1
                if flip(F,M,r):
                    local["flip",typ]+=1
                    continue
                A=actual(F,M)
                x=count(A,M)
                local["counted",typ]+=1
                if x==0:
                    assert independent_zero(A)
                    print("INDEPENDENT ZERO",F,[F.index(t) for t in M],r,flush=True)
                    raise SystemExit
                maximum=max(maximum,x)
                if minimum is None or x<minimum[0]:
                    minimum=x,lens,ki,ke,F,[F.index(t) for t in M],r
    stats.update(local)
    print(lens,dict(local),flush=True)
print("EXTERIOR TOTAL",dict(stats),"uncertified min and instance",minimum,"max",maximum,flush=True)
```
