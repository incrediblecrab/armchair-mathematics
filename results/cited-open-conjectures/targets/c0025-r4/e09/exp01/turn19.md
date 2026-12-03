```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import lcm, prod
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# He on 2058 points: H=Sp4(4):2, subdegrees 1,136,136,425,1360.
# Do not assume that the two 136 actions have the same class fusion.
F = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],dtype=np.uint16)
V = np.arange(256,dtype=np.uint16)
I = np.array([1,4,16,64],dtype=np.uint16)
scale = np.zeros((4,256),dtype=np.uint16)
for j in range(4):
    scale |= F[:,(V>>(2*j))&3] << (2*j)
def apply(A,x):
    return np.bitwise_xor.reduce([scale[(x>>(2*j))&3,A[j]] for j in range(4)],axis=0)
phi = np.zeros(256,dtype=np.uint16)
for j in range(4):
    t = (V>>(2*j))&3
    phi |= F[t,t]<<(2*j)
def root(i,t,neg):
    g=I.copy()
    for a,b in ([(0,1),(2,3)] if i==0 else [(1,2)]):
        if neg:
            a,b=b,a
        g[b] ^= t<<(2*a)
    return apply(g,V)
gens = [root(i,t,neg) for i in range(2) for neg in (False,True) for t in (1,2)]+[phi]
def group(gs):
    return PermutationGroup([Permutation(g.tolist()) for g in gs])
A,H = group(gens[:-1]),group(gens)
a,h = int(A.order()),int(H.order())
N = 2058*h
assert (a,h,N)==(979200,1958400,4030387200)
norm = V.copy()
for x in V[1:]:
    c = next((int(x)>>(2*j))&3 for j in range(4) if (int(x)>>(2*j))&3)
    norm[x]=scale[np.flatnonzero(F[c]==1)[0],x]
P=V[(V!=0)&(V==norm)]
pi=np.full(256,-1,dtype=np.int32)
pi[P]=np.arange(len(P))
def pt(g):
    return pi[norm[g[P]]].astype(np.uint16)

# Exceptional graph automorphism via wedge²_0 / symplectic bivector.
pairs=((0,1),(0,2),(1,3),(2,3))
def dual(g):
    M=((g[I][None,:]>>(2*np.arange(4)[:,None]))&3).astype(np.uint16)
    W=np.zeros(4,dtype=np.uint16)
    for k,(i,j) in enumerate(pairs):
        for s,(u,v) in enumerate(pairs):
            W[k]|=(F[M[u,i],M[v,j]]^F[M[u,j],M[v,i]])<<(2*s)
    sem=bool(g[2]!=scale[2,g[1]])
    return apply(W,phi if sem else V)
assert all(np.array_equal(dual(dual(g)),phi[g[phi]]) for g in gens)
pg=np.array([pt(g) for g in gens])
dg=np.array([pt(dual(g)) for g in gens])
def quad(x):
    return F[x&3,x>>6]^F[(x>>2)&3,(x>>4)&3]
def setorbit(seed,gs):
    seed=np.sort(np.array(seed,dtype=np.uint16))
    out=[seed]
    ix={seed.tobytes():0}
    for x in out:
        for y in np.sort(gs[:,x],axis=1):
            key=y.tobytes()
            if key not in ix:
                ix[key]=len(out)
                out.append(y)
    return np.asarray(out),ix
def induced(g,X,ix):
    return np.array([ix[y.tobytes()] for y in np.sort(g[X],axis=1)],dtype=np.uint16)
Q,qi=setorbit(np.flatnonzero(quad(P)==0),pg)
minus=quad(P)^F[2,F[P&3,P&3]]^F[P>>6,P>>6]
M,mi=setorbit(np.flatnonzero(minus==0),pg)
S,si=setorbit(np.flatnonzero((P&0xaa)==0),pg)
assert (Q.shape,M.shape,S.shape)==((136,25),(120,17),(1360,15))
qg=np.array([induced(g,Q,qi) for g in pg])
qd=np.array([induced(g,Q,qi) for g in dg])
def pairorbit(seed,U,W):
    out=[seed]
    ix={seed:0}
    for x,y in out:
        for s,t in zip(U[:,x],W[:,y]):
            key=(int(s),int(t))
            if key not in ix:
                ix[key]=len(out)
                out.append(key)
    return np.array(out),ix
def pairact(x,y,Z,ix):
    return np.array([ix[(int(i),int(j))] for i,j in zip(x[Z[:,0]],y[Z[:,1]])],dtype=np.uint16)
flags,fi=pairorbit((pi[1],pi[1]),pg,dg)
inc,ii=pairorbit((0,pi[1]),qg,dg)
# Under graph duality the plane representation is twisted a second time.
ddg=np.array([pt(dual(dual(g))) for g in gens])
inc2,jj=pairorbit((0,pi[1]),qd,ddg)
assert (len(flags),len(inc),len(inc2))==(425,1360,1360)

# Check the small-index subgroup reduction inside Sp4(4). In the standard
# maximal-subgroup list the relevant orders are 11520 (two parabolics),
# 8160 (two classes), 7200 (two classes), and 720 (subfield S6).
# For each suborbit, the normal Sp4(4) has either one orbit or two equal ones.
for n in (136,425,1360):
    print("Subdegree",n,"possible (A-index,maximal order,relative index):",
          [(r,m,m//(a//r)) for r in {n,n//2 if n%2==0 else n}
           for m in (11520,8160,7200,720) if a%r==0 and m%(a//r)==0])

# A parabolic is Sym_2(F4):GL2(4). For its index-8/16 subgroups the
# radical is transitive (GL2(4) has no subgroup of index 2,4,8,16).
# The scalar C3 forces any invariant additive kernel to be F4-linear,
# excluding index 8. Count the invariant F4-lines for index 16.
# The same fixed-point-free C3 makes complements in the quotient conjugate.
sym=np.array([[a0,b,b,c] for a0 in range(4) for b in range(4) for c in range(4)],
             dtype=np.uint16).reshape(64,2,2)
def mm(X,Y):
    return F[X[...,0,None],Y[...,None,0,:]]^F[X[...,1,None],Y[...,None,1,:]]
def enc(s):
    return int(s[0,0])+4*int(s[0,1])+16*int(s[1,1])
invariant=[]
for b in sym[1:]:
    line={enc(F[t,b]) for t in range(4)}
    if enc(b)!=min(line-{0}):
        continue
    glgen=[np.array(x,dtype=np.uint16) for x in ([[1,1],[0,1]],[[0,1],[1,0]],[[2,0],[0,1]])]
    if all(enc(mm(mm(g,b),g.T)) in line for g in glgen):
        invariant.append(sorted(line))
assert len(invariant)==1
print("Unique parabolic radical kernel for relative index 16:",invariant)
# For relative index 5 the radical is in the kernel; GL2(4) gives the flag
# stabilizer. In (A5 x A5):2, index 5 is impossible and index 10 comes
# from A4 x A5 inside its base (swapping factors rules out a symmetric
# index-10 subgroup of the base). This is a quadric with one of its lines.
# Thus the 1360 A-sets are the two quadric-line types and subfield geometries.
# All three stabilizers are self-normalizing and extend by field Frobenius.

tr=H.basic_transversals
k=min(range(len(tr)+1),key=lambda j:max(prod(map(len,tr[:j])),prod(map(len,tr[j:]))))
def expand(ss):
    a0=V[None,:]
    for s in ss:
        b=np.array([p.array_form for p in s.values()],dtype=np.uint16)
        a0=a0[:,b].reshape(-1,256)
    return a0
T,K=expand(tr[:k]),expand(tr[k:])
TI,KI=(np.argsort(t,axis=1).astype(np.uint16) for t in (T,K))
assert len(T)*len(K)==h
B=np.array(H.base)
it,ik=np.arange(len(T))[:,None],np.arange(len(K))[:,None]
def pack(y):
    return np.ascontiguousarray(y).view("V"+str(2*len(B))).ravel()
def matches(s,x):
    j=np.minimum(np.searchsorted(s,x),len(s)-1)
    return int(np.count_nonzero(s[j]==x))
def sig(g):
    p=g.tolist()
    used=bytearray(len(p))
    C=Counter()
    for i in range(len(p)):
        j,r=i,0
        while not used[j]:
            used[j]=1
            r+=1
            j=p[j]
        if r:
            C[r]+=1
    return tuple(sorted(C.items()))
orbs,rows={},[]
covered=0
def add(g):
    global covered
    st=sig(g)
    ts=pack(TI[it,g[T[:,B]]])
    if any(matches(s,ts) for s in orbs.get(st,())):
        return False
    orb=np.unique(pack(K[ik,g[KI[:,B]]]))
    assert len(K)%len(orb)==0
    cen=len(K)//len(orb)*matches(orb,ts)
    assert cen and h%cen==0
    size=h//cen
    orbs.setdefault(st,[]).append(orb)
    p,d,e=pt(g),pt(dual(g)),pt(dual(dual(g)))
    q,r=induced(p,Q,qi),induced(d,Q,qi)
    acts=(q,r,pairact(p,d,flags,fi),pairact(q,d,inc,ii),
          pairact(r,e,inc2,jj),induced(p,S,si),p,d,induced(p,M,mi),induced(d,M,mi))
    rows.append((g.copy(),size,tuple(sig(t) for t in acts)))
    covered+=size
    assert covered<=h
    return True
rng=np.random.default_rng(20261219)
add(V)
for i in range(5000):
    if covered==h:
        break
    g=gens[i] if i<len(gens) else T[rng.integers(len(T)),K[rng.integers(len(K))]]
    if add(g):
        v=g
        for j in range(2,lcm(*(k for k,m in sig(g)))):
            v=g[v]
            add(v)
assert covered==h
arows=[r for r in rows if r[0][2]==scale[2,r[0][1]]]
assert sum(s for g,s,acts in arows)==a
print("Sp4(4):2 ambient class count/sum",len(rows),covered,"inner mass",a,flush=True)
labels=["plus quadric","dual plus quadric","flags","quadric-line","dual quadric-line",
        "subfield","points","dual points","minus quadric","dual minus quadric"]
for i,label in enumerate(labels):
    f=[dict(ss[i]).get(1,0) for g,s,ss in arows]
    assert sum(v*s for v,(_,s,_) in zip(f,arows))==a
    D=sum(s for v,(_,s,_) in zip(f,arows) if v==0)
    print("Sp4(4)",label,"D",D,"delta",Fraction(D,a),"margin",325*D-89*a)

# Stronger than checking the overall histogram: each ambient class consists
# of elements with a common complete cycle type. For its intersection with H
# of mass m, its size is 2058*m/f and its centralizer contains each C_H(g).
def possible(sizes,f):
    sizes=tuple(sizes)
    @lru_cache(None)
    def split(mask):
        if not mask:
            return True
        first=mask&-mask
        rest=mask^first
        sub=rest
        while True:
            take=first|sub
            ss=[s for j,s in enumerate(sizes) if (take>>j)&1]
            Gs,rem=divmod(2058*sum(ss),f)
            if rem==0 and N%Gs==0 and all(Gs%s==0 for s in ss) and split(mask^take):
                return True
            if not sub:
                return False
            sub=(sub-1)&rest
    return split((1<<len(sizes))-1)

survivors=[]
for i,j in combinations_with_replacement(range(2),2):
    for k in (3,4,5):
        hist=Counter()
        bucket=defaultdict(list)
        for _,s,acts in rows:
            c=Counter({1:1})
            for b in (i,j,2,k):
                c.update(dict(acts[b]))
            assert sum(v*m for v,m in c.items())==2058
            hist[c[1]]+=s
            bucket[tuple(sorted(c.items()))].append(s)
        failed=[(dict(st)[1],ss) for st,ss in bucket.items() if not possible(ss,dict(st)[1])]
        D=N-2058*sum(Fraction(s,f) for f,s in hist.items())
        if not failed:
            assert D.denominator==1
            survivors.append(int(D))
            print("HE COMPATIBLE:",labels[i],labels[j],labels[k],"D",D,
                  "delta",D/N,"margin",325*D-89*N,"hist",sorted(hist.items()))
        else:
            print("He impossible restriction:",labels[i],labels[j],labels[k],
                  "first incompatible (fix,H-sizes)",failed[0])
assert survivors
print("He surviving exact D values:",sorted(set(survivors)),
      "all margins strictly positive:",all(325*D>89*N for D in survivors))

# Independent exclusion that needs only the two size-136 suborbits, even
# if the degree-1360 fusion is left unresolved.
for i,j in combinations_with_replacement(range(2),2):
    bound=1-sum(Fraction(s,h*(1+dict(ss[i]).get(1,0)+dict(ss[j]).get(1,0)))
                for _,s,ss in rows)
    print("He lower bound from 136-suborbits",i,j,bound,"gap",bound-Fraction(89,325))
```
