```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from pysat.solvers import Solver
import time

# Test global coexistence at the four unresolved prerequisite roots.
# Select ONE common support of robber types for ALL openings, and require
# that one representative of every selected type can coexist in a P6-free
# graph. Representative edges are NOT assumed to realize every robber move:
# distinct actual vertices of one type could supply different replies.
E=tuple(combinations(range(4),2)); Q=tuple(range(4))
vac=[tuple(t for t in Q if t!=j) for j in Q]
def bits(x):
    while x:
        a=x&-x;yield a.bit_length()-1;x-=a
def rel(b,p):
    return sum(((b>>E.index(tuple(sorted((p[i],p[j])))))&1)<<t for t,(i,j) in enumerate(E))
def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)
def seed(b,f):
    A=tuple(sum(1<<j for j in Q if i!=j and b>>E.index(tuple(sorted((i,j))))&1) for i in Q)
    for i in Q:A=add(A,(1<<i)|sum(1<<(4+j) for j in range(i) if f>>E.index((j,i))&1))
    return A
bad={}
for p in permutations(range(6)):
    k=sum(1<<t for t,(i,j) in enumerate(combinations(range(5),2)) if abs(p[i]-p[j])==1)
    bad.setdefault(k,set()).add(sum(1<<i for i in range(5) if abs(p[i]-p[5])==1))
@lru_cache(None)
def coord(n,j):
    h=1<<j
    return (((1<<(1<<n))-1)//((1<<h)+1))<<h
@lru_cache(None)
def cube(n,I,m):
    z=(1<<(1<<n))-1
    for t,i in enumerate(I):z &= coord(n,i) if m>>t&1 else ~coord(n,i)
    return z
def ext(A):
    n=len(A);z=((1<<(1<<n))-1)&~cube(n,Q,0)
    for I in combinations(range(n),5):
        k=sum(((A[i]>>j)&1)<<t for t,(i,j) in enumerate(combinations(I,2)))
        for m in bad.get(k,()):z&=~cube(n,I,m)
    return z
def paths(A,cap):
    out=[]
    def go(p,avail):
        v=p[-1]
        if len(p)==6:
            if p[0]<v:out.append(p)
            return
        rest=avail&~(A[v]|(1<<v))
        for w in bits(A[v]&avail):
            go(p+(w,),rest)
            if len(out)>=cap:return
    for v in range(len(A)):
        go((v,),((1<<len(A))-1)^(1<<v))
        if len(out)>=cap:break
    return out

def experiment(b,f,fs,end):
    A=seed(b,f);assert not paths(A,1)
    n=len(A);xs=list(bits(ext(A)));N=n+len(xs)
    aut=[p for p in permutations(Q) if rel(b,p)==b]
    i=1 if b==7 else 0
    F={h for h in range(64) if all(not all(g>>E.index(tuple(sorted((i,j))))&1
          for j in Q if i!=j) or min(rel(g,q) for q in aut if q[i]==i) in fs
          for g in (rel(h,p) for p in aut))}
    s=Solver(name="g4");counter=0
    def var():
        nonlocal counter
        counter+=1;return counter
    act={k:var() for k in range(n,N)}
    definite=[a for a in A]+[m for m in xs]
    for k,m in enumerate(xs,n):
        for v in bits(m):definite[v]|=1<<k
    nb=[a|(1<<i) for i,a in enumerate(definite)]
    ev={}
    for k,m in enumerate(xs,n):
        ok=ext(add(A,m))
        for l in range(n,k):
            t=xs[l-n];no=bool(ok>>t&1);yes=bool(ok>>(t|(1<<n))&1)
            if not no and not yes:s.add_clause([-act[k],-act[l]])
            if yes:nb[k]|=1<<l;nb[l]|=1<<k
            if yes and no:ev[l,k]=var()
            elif yes:definite[k]|=1<<l;definite[l]|=1<<k
    cs=list(combinations_with_replacement(range(n),3));ix={c:k for k,c in enumerate(cs)}
    lists=[tuple(bits(a|(1<<i))) for i,a in enumerate(A)]
    mv=[tuple({ix[tuple(sorted(t))] for t in product(*(lists[i] for i in c))}) for c in cs]
    full=(1<<N)-1
    T=[full&~(nb[i]|nb[j]|nb[k]) for i,j,k in cs]
    # Quartet propagation uses only the other three already named winners.
    for j in Q:
        d=ix[vac[j]]
        for r in list(bits(T[d])):
            g=f
            for t,(a,l) in enumerate(E):
                if j not in (a,l):continue
                h=l if a==j else a
                if nb[4+h]>>r&1:g|=1<<t
                else:g&=~(1<<t)
            if g not in F:T[d]&=~(1<<r)
    W=[{r:var() for r in bits(z)} for z in T]
    for k,row in enumerate(W):
        s.add_clause(list(row.values()))
        for r,v in row.items():
            if r>=n:s.add_clause([-v,act[r]])
    for j in Q:s.add_clause([W[ix[vac[j]]][4+j]])
    for d,ds in enumerate(mv):
        # The cop move graph is undirected. Reuse a single reach literal
        # for every predecessor that asks for a reply from r to opening d.
        origins=set().union(*(W[k].keys() for k in ds))
        for r in origins:
            reach=var()
            s.add_clause([-reach]+[W[d][t] for t in bits(T[d]&nb[r])])
            for k in ds:
                if r in W[k]:s.add_clause([-W[k][r],reach])
    stats=Counter();first=None
    while time.monotonic()<end:
        if not s.solve():
            s.delete();return "closed",stats,first
        pos={v for v in s.get_model() if v>0}
        V=list(range(n))+[r for r,l in act.items() if l in pos]
        H=[0]*len(V)
        for h,l in combinations(range(len(V)),2):
            r,t=V[h],V[l]
            if definite[r]>>t&1 or ev.get((r,t),0) in pos:
                H[h]|=1<<l;H[l]|=1<<h
        pp=paths(H,96)
        stats["support models"]+=1
        if pp:
            for p in pp:
                cl=[-act[V[v]] for v in p if V[v]>=n]
                for h,l in combinations(range(6),2):
                    pair=tuple(sorted((V[p[h]],V[p[l]])))
                    if pair in ev:cl.append(ev[pair]*(-1 if l==h+1 else 1))
                s.add_clause(cl)
            stats["path clauses"]+=len(pp)
            continue
        stats["P6-free supports"]+=1
        if first is None:
            first=(len(V),len(pp),xs and [xs[r-n] for r in V[n:]],
                   [H[k]&((1<<k)-1) for k in range(n,len(V))])
        # Every realized support also needs residual holes for a SECOND
        # leaf. Test all three pairs (center,leaf) in the same actual
        # support graph; failure here is not an abstract impossibility.
        def has_hole(z):
            def go(p,avail):
                v=p[-1]
                for w in bits(H[v]&avail):
                    if len(p)>=3 and H[w]>>p[0]&1:return True
                    if len(p)>1 and H[w]>>p[0]&1:continue
                    if len(p)<5 and go(p+(w,),avail&~(1<<w)&~(H[v] if len(p)>1 else 0)):return True
                return False
            return any(go((v,),z&~(1<<v)) for v in bits(z))
        univ=(1<<len(H))-1
        holes=tuple(has_hole(univ&~(H[0]|H[j]|1|(1<<j))) for j in (1,2,3))
        stats[("residual holes",holes)]+=1
        s.delete();return "feasible support only",stats,first
    s.delete();return "cutoff",stats,first

beg=time.monotonic()
for b,fs in [(7,{31}),(31,{63}),(63,{31,63})]:
    for f in sorted(fs):
        result,stats,ex=experiment(b,f,fs,min(beg+250,time.monotonic()+58))
        print("Q",b,"quartet",f,result,"counts",dict(stats),
              "first support (order,P6 witnesses,old masks,incremental edge masks)",ex,flush=True)
```
