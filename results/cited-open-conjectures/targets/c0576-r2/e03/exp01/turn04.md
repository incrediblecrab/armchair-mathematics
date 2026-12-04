```python
from itertools import combinations, product
from collections import Counter
import numpy as np
import sympy as sp

E,T=frozenset(range(2,12)),frozenset(range(2,8))
K,J=frozenset((8,9)),frozenset((2,8,10))
def span(S):
    U={0}
    for x in S: U|={y^x for y in U}
    return frozenset(U)
def key(S): return tuple(sorted(S))
def tau(S): return frozenset(x^int(bool(x&4)) for x in S)
def orb(fs): return [tuple(sorted({f,tau(f)},key=key)) for f in fs if key(f)<=key(tau(f))]
F=[sorted({span(s)&E for s in combinations(E,k) if len(span(s))==2**k},key=key) for k in range(5)]
L,H=F[2:4]; I=[l for l in L if l<=T]; X=[l for l in L if not l<=T]; P=[p for p in H if p!=T]
def c2(x): return x*(x-1)//2
def c3(x): return x*(x-1)*(x-2)//6
O=orb(I); imap=[next(n for n,u in enumerate(O) if i in u) for i in I]
parent=np.array([I.index(p&T) for p in P])
above=np.array([[n for n,p in enumerate(P) if x<p] for x in X])
see=np.array([[int(n in parent[js]) for n in range(len(I))] for js in above])
inc=np.array([[int(l<p) for p in H] for l in L]); k=inc.sum(1)
pairs=[n for n,i in enumerate(I) if len(i)==2]
kx,jx=X.index(K),X.index(J)
B0=frozenset((2,3,8,9,10,11)); B1=frozenset((2,4,6,8,10))
three=[(8,B0),(8,B1),(10,B0)]
for x,B in three:
    print("point-plane cut",x,key(B),[key(l) for l in L if x in l<B])
opt=[]
for u in O:
    p0=[p for p in P if p&T==u[0]]
    choices=[]
    for val in product(range(3),repeat=len(p0)):
        e=dict(zip(p0,val))
        if len(u)>1: e.update({tau(p):v for p,v in zip(p0,val)})
        if sum(val)<=2 and all(v>=max(int(K<p),2*int(J<p)) for p,v in e.items()):
            choices.append(e)
    opt.append(choices)
es=[np.array([next(g[p] for g in gs if p in g) for p in P]) for gs in product(*opt)]
def inverse_chi(a,b,c,B,k):
    out=np.full(c.shape[0],-c3(a-1),dtype=np.int64)
    for j in range(1,int(b.max())+1):
        out+=((b>=j)*((j-1)*(j-2)//2)).sum(1)
    for j in range(1,int(c.max())+1):
        out+=((c>=j)*(1-j)*(1-a+B+j*(1-k))).sum(1)
    return out
for h in (4,5,6):
    a=h+2
    C=np.array(list(product(range(h+1),repeat=len(O))))[:,imap]
    keep=C[:,pairs].sum(1)<=h
    for p in T: keep&=C[:,[j for j,i in enumerate(I) if p in i]].sum(1)<=h
    C=C[keep]; counts=Counter(); near=None
    for e in es:
        bb=C[:,parent]+e
        cap=e[above].min(1)
        low=np.maximum(0,(bb[:,above].sum(2)-a+1)//2)
        ok=(bb.max(1)<=h)&(low<=cap).all(1)&(low[:,kx]<=1)
        cc,bb,low=C[ok],bb[ok],low[ok]
        if not len(cc): continue
        low[:,kx]=1
        de=np.array([int((e[parent==i]==2).any()) for i in range(len(I))])
        optional=[u for u in orb(X) if J not in u and K not in u and cap[X.index(u[0])]==2]
        for bits in product(range(2),repeat=len(optional)):
            S=np.zeros(len(X),dtype=int); S[jx]=1
            for u,bit in zip(optional,bits):
                for x in u: S[X.index(x)]=bit
            use=(low<=1+S).all(1); n=int(use.sum())
            if not n: continue
            b=np.zeros((n,len(H)),dtype=np.int64); b[:,H.index(T)]=h
            b[:,[H.index(p) for p in P]]=bb[use]
            c=np.zeros((n,len(L)),dtype=np.int64)
            c[:,[L.index(i) for i in I]]=cc[use]
            c[:,[L.index(x) for x in X]]=np.maximum(low[use],2*S)
            B=b@inc.T
            q=c3(a-1)-c3(b).sum(1)+((1-a+B)*c2(c)-2*(k-1)*c3(c+1)).sum(1)
            V=a**3-(b**3).sum(1)-(3*(a-B)*c*c+2*(k-1)*c**3).sum(1)
            d=h+1-int(S.sum()); r=cc[use]+de-S@see
            assert np.array_equal(q,c2(d-1)-c2(r).sum(1))
            assert np.array_equal(q,-inverse_chi(a,b,c,B,k))
            slack=d-r[:,pairs].sum(1)
            assert np.array_equal(slack,a+2-B[:,L.index(K)]+int(S@(see[:,pairs].sum(1)-1)))
            assert np.all(slack>=0)
            counts["checked"]+=n
            alive=q<0; counts["negative"]+=int(alive.sum())
            for j,(x,p) in enumerate(three,1):
                req=c[:,[u for u,l in enumerate(L) if x in l<p]].sum(1)
                fail=alive&(req>b[:,H.index(p)])
                counts["cut "+str(j)]+=int(fail.sum())
                if j==3 and fail.any():
                    for t in np.flatnonzero(fail):
                        score=(int(V[t]),int(-q[t]))
                        if near is None or near[0]<score:
                            near=(score,int(q[t]),int(req[t]),int(b[t,H.index(p)]),
                                  [(key(f),int(y)) for fs,vs in ((L,c[t]),(H,b[t])) for f,y in zip(fs,vs) if y])
                alive&=~fail
            assert not alive.any()
    print("h",h,dict(counts),"max-volume last-cut near miss",near,flush=True)

# Direct witnesses from Definition 1.1 for the sharp family: test the base
# and its direction separately on every strict interval, including covers.
U67=frozenset((6,7))
def heights(h):
    z={f:0 for fs in F for f in fs}
    z[E],z[T],z[frozenset((2,3))],z[U67],z[J],z[K]=h+2,h,1,h-2,2,1
    for p in P:
        if p==B0: z[p]=3
        elif J<p: z[p]=2
        elif frozenset((4,5,8,9))==p: z[p]=1
        elif U67<p: z[p]=h if K<p else h-2
    return z
base=heights(4)
incz={f:int(U67<=f) for f in base}
def comps(n,t):
    if t==1:
        yield (n,)
    else:
        for i in range(n+1):
            for v in comps(n-i,t-1): yield (i,)+v
def cert(z,inc_only=False):
    cnt=Counter(); den=Counter(); full=None
    for ra,fs in enumerate(F):
        for A in fs:
            for rb in range(ra+1,5):
                for B in F[rb]:
                    if not A<B: continue
                    G=[g for g in z if A<g<B]
                    pp=sorted(B-A)
                    if inc_only:
                        w=dict.fromkeys(pp,0); t=1
                        if z[B]!=z[A]: w[min(U67-A)]=1
                    elif rb==ra+1:
                        w=dict.fromkeys(pp,0); t=1; w[pp[0]]=z[B]-z[A]
                    else:
                        atoms=[u for u in F[ra+1] if A<u<B]
                        lo=np.array([z[u]-z[A] for u in atoms])
                        budget=z[B]-z[A]-int(lo.sum()); assert budget>=0
                        M=np.array([[int(u<=g) for u in atoms] for g in G]); needs=np.array([z[g]-z[A] for g in G])
                        for t in (1,2,3):
                            found=False
                            for shift in comps(t*budget,len(atoms)):
                                v=t*lo+shift
                                if (M@v>=t*needs).all():
                                    w=dict.fromkeys(pp,0)
                                    for u,y in zip(atoms,v): w[min(u-A)]=int(y)
                                    found=True; break
                            if found: break
                        assert found,(key(A),key(B))
                    assert sum(w.values())==t*(z[B]-z[A])
                    assert all(sum(w[i] for i in g-A)>=t*(z[g]-z[A]) for g in G)
                    cnt[rb-ra]+=1; den[t]+=1
                    if rb-ra==4: full=(w,t)
    return sorted(cnt.items()),dict(den),full
print("base interval certificates",cert(base),flush=True)
print("increment interval certificates",cert(incz,True),flush=True)
t=sp.symbols('t', integer=True, nonnegative=True)
z={f:base[f]+t*incz[f] for f in base}; a=z[E]
p2=lambda v:v*(v-1)/2
p3=lambda v:v*(v-1)*(v-2)/6
a=sp.sympify(a); z={f:sp.sympify(v) for f,v in z.items()}
V=a**3-sum(z[p]**3 for p in H); terms=[p3(a-1),-sum(p3(z[p]) for p in H),sp.Integer(0)]
for l in L:
    c=z[l]; bs=[z[p] for p in H if l<p]; B,k0=sum(bs),len(bs)
    V-=3*(a-B)*c*c+2*(k0-1)*c**3
    terms[2]+=(1-a+B)*p2(c)-2*(k0-1)*p3(c+1)
print("equality family h=4+t: V,Q, Q components",sp.expand(V),sp.expand(sum(terms)),list(map(sp.factor,terms)))
```

