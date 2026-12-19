```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import numpy as np
import sympy as sp

# Test the Moorhouse-Williford Maslov-index schemes on the double covers
# of Sp(2d,q) dual polar spaces, and ordinary direct-product schemes.
# The Maslov relations are labeled (polar distance, sign bit).
# On a geodesic the Maslov sign is coherent. Of the a_i neighbors that
# stay at distance i, exactly half give each sign. Thus on the two
# characters of the sheet involution the radial adjacency matrices have
# the same off-diagonals and diagonals a_i and 0, respectively.
def distance_basis(b,c,a):
    d=len(b)
    L=np.diag(np.array(a,dtype=object))
    for j in range(d):
        L[j,j+1],L[j+1,j]=b[j],c[j]
    P=[np.eye(d+1,dtype=object),L]
    for j in range(1,d):
        Z=L@P[j]-a[j]*P[j]-b[j-1]*P[j-1]
        assert np.all(Z%c[j]==0)
        P.append(Z//c[j])
    assert np.array_equal(L@P[d],a[d]*P[d]+b[d-1]*P[d-1])
    return np.array(P,dtype=object)

def metric(b,c):
    return distance_basis(b,c,[b[0]-v-w for v,w in zip(tuple(b)+(0,),(0,)+tuple(c))])

def maslov(d,q):
    assert q%4==1
    line=lambda j:(q**j-1)//(q-1)
    b=[q**(j+1)*line(d-j) for j in range(d)]
    c=[line(j) for j in range(1,d+1)]
    H=metric(b,c)
    K=distance_basis(b,c,[0]*(d+1))
    r=2*d+2
    P=np.empty((r,r,r),dtype=object)
    for t,u,v in product(range(2),repeat=3):
        Z=H+(-1)**(t+u+v)*K
        assert np.all(Z%2==0)
        P[t::2,u::2,v::2]=Z//2
    return P,H

# Independent coordinate reconstruction of every intersection number for
# d=2,q=5, with Lagrangians oriented by their RREF bases.
def coordinate_check():
    q=5
    def pairing(x,y):
        return (x[0]*y[2]+x[1]*y[3]-x[2]*y[0]-x[3]*y[1])%q
    V=[]
    for piv in combinations(range(4),2):
        free=[(i,j) for i in range(2) for j in range(piv[i]+1,4) if j not in piv]
        for vals in product(range(q),repeat=len(free)):
            A=[[0]*4 for _ in range(2)]
            for i,j in enumerate(piv): A[i][j]=1
            for (i,j),v in zip(free,vals): A[i][j]=v
            if not pairing(*A): V.append((A,piv))
    N=len(V)
    assert N==(q+1)*(q*q+1)
    D=np.zeros((N,N),dtype=int)
    neg=D.copy()
    for h,(A,_) in enumerate(V):
        for j,(B,piv) in enumerate(V[:h]):
            C=[[pairing(a,b) for b in B] for a in A]
            z=(C[0][0]*C[1][1]-C[0][1]*C[1][0])%q
            if z:
                d=2
            else:
                d=1
                t=next(t for t in (0,1) if C[0][t] or C[1][t])
                v=(C[1][t],-C[0][t])
                w=tuple((v[0]*A[0][p]+v[1]*A[1][p])%q for p in piv)
                a=0 if v[1]%q else 1
                b=0 if w[1]%q else 1
                z=((v[1] if a==0 else -v[0])*(w[1] if b==0 else -w[0])*C[a][b])%q
                assert z
            D[h,j]=D[j,h]=d
            neg[h,j]=neg[j,h]=int(pow(z,(q-1)//2,q)!=1)
    R=np.empty((2*N,2*N),dtype=int)
    for u,v in product(range(2),repeat=2):
        R[u::2,v::2]=2*D+(neg^u^v)
    P,_=maslov(2,q)
    r=len(P)
    for y in range(len(R)):
        M=np.bincount(r*R[y]+R[0],minlength=r*r).reshape(r,r)
        assert np.array_equal(M,P[:,R[0,y],:])
    print("Explicit 312-vertex Maslov check passed for all base-pair counts.",flush=True)

def tensor(P,Q):
    r=len(P)*len(Q)
    return (P[:,None,:,None,:,None]*Q[None,:,None,:,None,:]).reshape(r,r,r)

x=sp.Symbol("x")
X=sp.Poly(x,x,domain=sp.QQ)
O=X**0
@lru_cache(None)
def compare(b,c):
    d,k=len(b),b[0]
    a=[k-v-w for v,w in zip(b+(0,),(0,)+c)]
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
    def gap(i,e): return sign(i*i*S[e]-e*e*S[i])
    return f,(l,h),S,gap(d-1,d),[
        (i,gap(i,d-1),gap(i,d),gap(i,i+2)) for i in range(d//2+1,d-1)]

def bits(z):
    while z:
        a=z&-z
        yield a.bit_length()-1
        z^=a

stats=defaultdict(Counter)
arrays=defaultdict(set)
nearest={}
outliers={}
def scan(group,name,P,labels):
    r=len(P)
    assert 6<=r<=12 and labels[0]==(0,0)
    k=P[:,0,:].sum(axis=1)
    assert np.all(P>=0) and np.array_equal(P[0],np.eye(r,dtype=int))
    assert np.array_equal(P[:,0,:],np.diag(k))
    assert np.all(P.sum(axis=0)==k[None,:]) and np.all(P.sum(axis=2)==k[:,None])
    W=P*k[None,:,None]
    assert np.array_equal(W,W.transpose(0,2,1))
    sup=[tuple(sum(1<<int(j) for j in np.flatnonzero(row)) for row in M) for M in P]
    unions=[(0,)*r]
    C=stats[group]
    C["scheme_presentations"]+=1
    for m in range(1,1<<(r-1)):
        C["unions"]+=1
        bit=m&-m
        rows=tuple(a|b for a,b in zip(unions[m^bit],sup[bit.bit_length()]))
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
        J=[list(bits(z)) for z in parts]
        M=P[rel].sum(axis=0)
        Q=np.column_stack([M[:,j].sum(axis=1) for j in J])
        if any(np.any(Q[j]!=Q[j[0]]) for j in J): continue
        L=Q[[j[0] for j in J]]
        b,c=tuple(map(int,L.diagonal(1))),tuple(map(int,L.diagonal(-1)))
        C["DR"]+=1
        C["multi_DR"]+=int(len(rel)>1)
        C["disconnected_DR"]+=int(seen!=(1<<r)-1)
        arrays[group].add((b,c))
        f,(l,h),S,end,tests=compare(b,c)
        C[("larger_D","endpoint_tie","larger_D-1")[end+1]]+=1
        labels_used=tuple(labels[j] for j in rel)
        if end>0:
            outliers.setdefault((b,c),(name,labels_used,(l,h)))
        for i,p,q,step in tests:
            C["interior_tests"]+=1
            C["loss_to_both"]+=int(max(p,q)<0)
            C["two_step_drops"]+=int(step>0)
            if min(p,q)>0:
                C["counterexample"]+=1
                gaps=[i*i*S[e]-e*e*S[i] for e in (d-1,d)]
                print("COUNTEREXAMPLE:",name,labels_used,b,c,"theta1",f.as_expr(),(l,h),
                      "i",i,"positive gaps",
                      [v.eval(l) if l==h else v.as_expr() for v in gaps],flush=True)
            if l==h and len(rel)>1:
                gaps=tuple((i*i*S[e]-e*e*S[i]).eval(l) for e in (d-1,d))
                ratio=min(i*i*S[e].eval(l)/(e*e*S[i].eval(l)) for e in (d-1,d))
                if group not in nearest or ratio>nearest[group][0]:
                    nearest[group]=(ratio,name,labels_used,b,c,l,i,gaps)

def scan_product(group,n1,P,n2,Q):
    scan(group,(n1,n2),tensor(P,Q),list(product(range(len(P)),range(len(Q)))))

coordinate_check()
for d in range(2,6):
    for q in (5,9,13,17,25,29,37):
        P,H=maslov(d,q)
        labels=list(product(range(d+1),range(2)))
        scan("Maslov",("Sp",2*d,q,"Maslov double"),P,labels)
        scan_product("split polar",("Sp",2*d,q),H,"K2",metric((1,),(1,)))
print("Maslov and split polar done",flush=True)

small={}
def add(name,b,c): small[name]=metric(b,c)
for name,k,mu in [("Petersen",3,1),("Clebsch",5,2),("Hoffman-Singleton",7,1),
                  ("Gewirtz",10,2),("M22",16,4),("Higman-Sims",22,6)]:
    add(name,(k,k-1),(1,mu))
for q in (2,3,4,5,7,8):
    for d,s,t in [(2,q,q),(2,q,q*q),(2,q*q,q),
                  (3,q,q),(3,q,q**3),(3,q**3,q)]:
        add(("generalized polygon",2*d,s,t),
            (s*(t+1),)+(s*t,)*(d-1),(1,)*(d-1)+(t+1,))
for q in (2,8,32):
    for s,t in ((q,q*q),(q*q,q)):
        add(("Ree-Tits octagon",s,t),(s*(t+1),)+(s*t,)*3,(1,1,1,t+1))
for q in (2,3,4,5):
    add(("projective plane incidence",q),(q+1,q,q),(1,1,q+1))
    add(("symplectic GQ incidence",q),(q+1,q,q,q),(1,1,1,q+1))
for name,b,c in [
    ("icosahedron",(5,2,1),(1,2,5)),("Sylvester",(5,4,2),(1,1,4)),
    ("Pappus",(3,2,2,1),(1,1,2,3)),("Coxeter",(3,2,2,1),(1,1,1,2)),
    ("dodecahedron",(3,2,1,1,1),(1,1,1,2,3)),
    ("shortened extended ternary Golay",(22,20,18,2,1),(1,2,9,20,22))]:
    add(name,b,c)
for name,P in small.items():
    for m in (2,3):
        scan_product("complete factor",name,P,("K",m),metric((m-1,),(1,)))
for a,P in small.items():
    if len(P)!=3: continue
    for b,Q in small.items():
        if len(Q)!=4: continue
        scan_product("rank 3 by rank 4",a,P,b,Q)
for g,C in stats.items(): print(g,dict(C),"distinct DR arrays",len(arrays[g]))
print("Combined",dict(sum(stats.values(),Counter())),"distinct DR arrays",compare.cache_info().currsize)
for g,rec in nearest.items(): print("Best multi-relation rational-theta interior ratio",g,rec)
for arr,rec in outliers.items(): print("D-1 winner:",arr,rec)
```
