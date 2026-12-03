```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import factorial
import numpy as np
import sympy as sp

# Standard finite Coxeter schemes: orbitals on W/W_I. Enumerate every
# one- and two-mark parabolic of the types below with index <= 4096.
# A mark is a node outside I. Relation labels are least orbit vertices
# in breadth-first order, with generators applied in increasing order.
def diagram(t,n):
    if t in "DE":
        edges=[(j,j+1,3) for j in range(n-2)]
        return edges+[(n-3 if t=="D" else 2,n-1,3)]
    m=[3]*(n-1)
    if t=="B": m[-1]=4
    if t=="F": m[1]=4
    if t=="H": m[0]=5
    return [(j,j+1,v) for j,v in enumerate(m)]

def order(nodes,edges):
    unseen=set(nodes)
    total=1
    while unseen:
        s=unseen.pop()
        V,stack={s},[s]
        while stack:
            a=stack.pop()
            for u,v,m in edges:
                if a not in (u,v): continue
                b=u+v-a
                if b in unseen:
                    unseen.remove(b)
                    V.add(b)
                    stack.append(b)
        E=[(u,v,m) for u,v,m in edges if u in V and v in V]
        n=len(V)
        deg=Counter(j for u,v,m in E for j in (u,v))
        if any(m==5 for u,v,m in E):
            g={2:10,3:120,4:14400}[n]
        elif any(m==4 for u,v,m in E):
            u,v,_=next(e for e in E if e[2]==4)
            g=1152 if min(deg[u],deg[v])>1 else (1<<n)*factorial(n)
        elif 3 in deg.values():
            a=next(j for j in V if deg[j]==3)
            nbr={j:[u+v-j for u,v,m in E if j in (u,v)] for j in V}
            arms=[]
            for b in nbr[a]:
                p,z,h=a,b,1
                while deg[z]==2:
                    p,z=z,next(i for i in nbr[z] if i!=p)
                    h+=1
                arms.append(h)
            if sorted(arms)[:2]==[1,1]:
                g=(1<<(n-1))*factorial(n)
            else:
                g={6:51840,7:2903040,8:696729600}[n]
        else:
            g=factorial(n+1)
        total*=g
    return total

def orbitals(t,n,edges,marks,index):
    adj=[[] for _ in range(n)]
    for a,b,m in edges:
        adj[a].append((b,5 if m==5 else 1))
        adj[b].append((a,{3:1,4:2,5:5}[m]))
    if t=="H":
        # Consecutive coordinates encode a+b*phi, phi**2=1+phi.
        z0=tuple(v for j in range(n) for v in (int(j in marks),0))
        def reflect(z,j):
            a,b=z[2*j:2*j+2]
            if not (a or b): return z
            w=list(z)
            w[2*j:2*j+2]=(-a,-b)
            for i,f in adj[j]:
                c,d=(b,a+b) if f==5 else (a,b)
                w[2*i]+=c
                w[2*i+1]+=d
            return tuple(w)
    else:
        z0=tuple(int(j in marks) for j in range(n))
        def reflect(z,j):
            a=z[j]
            if not a: return z
            w=list(z)
            w[j]=-a
            for i,f in adj[j]: w[i]+=f*a
            return tuple(w)
    V,ix,par,gen,T=[z0],{z0:0},[-1],[-1],[]
    for h,z in enumerate(V):
        row=[]
        for j in range(n):
            w=reflect(z,j)
            u=ix.get(w)
            if u is None:
                u=len(V)
                ix[w]=u
                V.append(w)
                par.append(h)
                gen.append(j)
            row.append(u)
        T.append(row)
    N=len(V)
    assert N==index,(t,n,marks,N,index)
    I=[j for j in range(n) if j not in marks]
    color=[-1]*N
    reps=[]
    for h in range(N):
        if color[h]>=0: continue
        r=len(reps)
        if r==12: return "rank>12",None,None
        reps.append(h)
        color[h]=r
        stack=[h]
        while stack:
            z=stack.pop()
            for j in I:
                v=T[z][j]
                if color[v]<0:
                    color[v]=r
                    stack.append(v)
    r=len(reps)
    if r<6: return "rank<6",None,None
    T=np.array(T,dtype=int).T
    color=np.array(color,dtype=int)
    ids=np.arange(N)
    P=np.empty((r,r,r),dtype=np.int64)
    for h,z in enumerate(reps):
        dest=ids
        while z:
            dest=T[gen[z],dest]
            z=par[z]
        P[:,h,:]=np.bincount(r*color[dest]+color,minlength=r*r).reshape(r,r)
    if not np.array_equal(P[:,:,0],np.eye(r,dtype=int)):
        return "nonsymmetric",None,None
    k=np.bincount(color)
    assert np.array_equal(P[0],np.eye(r,dtype=int))
    assert np.all(P.sum(axis=0)==k[None,:]) and np.all(P.sum(axis=2)==k[:,None])
    W=P*k[None,:,None]
    assert np.array_equal(W,W.transpose(0,2,1))
    return "scanned",P,reps

x=sp.Symbol("x")
X=sp.Poly(x,x,domain=sp.QQ)
O=X**0

@lru_cache(None)
def compare(b,c):
    d,k=len(b),b[0]
    a=[k-B-C for B,C in zip(b+(0,),(0,)+c)]
    f,g=O,X-a[0]
    for j in range(1,d+1):
        f,g=g,(X-a[j])*g-b[j-1]*c[j-1]*f
    f=g.exquo(X-k)
    roots=f.intervals(eps=sp.Rational(1,2**24))
    assert len(roots)==d and all(m==1 for iv,m in roots)
    l,h=roots[-1][0]
    z=sp.ceiling(l)
    if z<=h and f.eval(z)==0: l=h=z
    S=[0*O,O]
    for j in range(1,d):
        v=k*O+(X-k)*S[j]+c[j-1]*(S[j]-S[j-1])
        S.append(S[j]+v.mul_ground(sp.Rational(1,b[j])))
    assert (k*O+(X-k)*S[d]+c[-1]*(S[d]-S[d-1])).monic()==f
    def sign(p):
        if l==h: return int(sp.sign(p.eval(l)))
        if p.is_zero: return 0
        common=f.gcd(p)
        if common.degree()>0 and common.count_roots(l,h): return 0
        u,w=l,h
        while True:
            lo=hi=0
            for a in p.all_coeffs():
                v=(lo*u,lo*w,hi*u,hi*w)
                lo,hi=min(v)+a,max(v)+a
            if lo>0: return 1
            if hi<0: return -1
            u,w=f.refine_root(u,w,steps=6)
    def gap(i,j): return i*i*S[j]-j*j*S[i]
    return (f,(l,h),S,sign(gap(d-1,d)),
            [(i,sign(gap(i,d-1)),sign(gap(i,d)),sign(gap(i,i+2)))
             for i in range(d//2+1,d-1)])

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u

stats=defaultdict(Counter)
ranks=Counter()
records={}
multi_records={}
def scan(t,name,P,reps):
    C=stats[t]
    r=len(P)
    ranks[r]+=1
    sup=[tuple(sum(1<<int(j) for j in np.flatnonzero(row)) for row in M) for M in P]
    unions=[(0,)*r]
    for m in range(1,1<<(r-1)):
        C["unions"]+=1
        v=m&-m
        rows=tuple(a|b for a,b in zip(unions[m^v],sup[v.bit_length()]))
        unions.append(rows)
        parts,seen,front=[1],1,1
        while front:
            nxt=0
            for j in bits(front): nxt|=rows[j]
            front=nxt&~seen
            if front:
                parts.append(front)
                seen|=front
        d=len(parts)-1
        if d<5: continue
        C["D>=5"]+=1
        rel=list(bits(m<<1))
        J=[list(bits(v)) for v in parts]
        M=P[rel].sum(axis=0)
        Q=np.column_stack([M[:,j].sum(axis=1) for j in J])
        if any(np.any(Q[j]!=Q[j[0]]) for j in J): continue
        L=Q[[j[0] for j in J]]
        b,c=tuple(map(int,L.diagonal(1))),tuple(map(int,L.diagonal(-1)))
        C["DR"]+=1
        C["multi_DR"]+=int(len(rel)>1)
        C["disconnected_DR"]+=int(seen!=(1<<r)-1)
        f,(l,h),S,end,tests=compare(b,c)
        C[("larger_D","endpoint_tie","larger_D-1")[end+1]]+=1
        rec=(name,tuple(reps[j] for j in rel),b,c,(l,h))
        records.setdefault((b,c),rec)
        if len(rel)>1: multi_records.setdefault((b,c),rec)
        for i,p,q,step in tests:
            C["interior_tests"]+=1
            C["loss_to_both"]+=int(max(p,q)<0)
            C["two_step_drops"]+=int(step>0)
            if min(p,q)>0:
                C["counterexample"]+=1
                gaps=[i*i*S[e]-e*e*S[i] for e in (d-1,d)]
                print("COUNTEREXAMPLE:",rec,"theta1 defining polynomial",f.as_expr(),
                      "interior i",i,"positive gaps",
                      [v.eval(l) if l==h else v.as_expr() for v in gaps],flush=True)

for t,ns in [("A",range(4,11)),("B",range(3,10)),("D",range(4,10)),
             ("F",[4]),("H",[3,4]),("E",[6,7,8])]:
    for n in ns:
        nodes=tuple(range(n))
        E=diagram(t,n)
        W=order(nodes,E)
        for s in (1,2):
            for marks in combinations(nodes,s):
                idx=W//order(set(nodes)-set(marks),E)
                if idx>4096:
                    stats[t]["over_index_cap"]+=1
                    continue
                status,P,reps=orbitals(t,n,E,marks,idx)
                stats[t][status]+=1
                if P is not None: scan(t,(t,n,marks,idx),P,reps)
    print("Coxeter",t,dict(stats[t]),flush=True)
print("Combined",dict(sum(stats.values(),Counter())),"ranks",dict(sorted(ranks.items())))
print("Distinct DR arrays",len(records),"of which seen in multi-relation unions",len(multi_records))
for rec in multi_records.values(): print("Multi-relation survivor",rec)
for rec in records.values():
    if rec[0][0] in "FHE": print("Exceptional-type survivor",rec)
```
