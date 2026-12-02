```python
from collections import Counter, defaultdict, deque
from itertools import combinations
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

# Test orbital fusions for the central triple cover of M22, rather than only
# its quotient. Reconstruct the cover from the 330-octad action itself.
def perm(*cc):
    p=list(range(24))
    for c in cc:
        for i,j in zip(c,c[1:]+c[:1]): p[i-1]=j-1
    return tuple(p)
def mul(p,q): return tuple(p[j] for j in q)
def inv(p): return tuple(p.index(i) for i in range(len(p)))
def PG(pp): return PermutationGroup([Permutation(list(p)) for p in pp])
g=perm(list(range(1,24)))
h=perm([3,17,10,7,9],[4,13,14,19,5],[8,18,11,12,23],[15,20,22,21,16])
z=perm([1,24],[2,23],[3,12],[4,16],[5,18],[6,10],[7,20],[8,14],
       [9,21],[11,17],[13,22],[15,19])
J=PG([g,h]).stabilizer(22)
small=[]
for v in J.generators:
    if small and PG(small).contains(v): continue
    small.append(tuple(v.array_form))
    if PG(small).order()==443520: break
assert PG(small).order()==443520
outer=mul(inv(g),mul(z,g))
assert PG(small+[outer]).order()==887040

code=[0]
for j in range(12): code += [w^(0xc75<<j) for w in code]
X=sorted(w for w in code if w.bit_count()==8 and w<1<<22)
assert len(X)==330
n=len(X)
idx={w:i for i,w in enumerate(X)}
N=[[j for j,v in enumerate(X) if not w&v] for w in X]
assert all(len(nb)==7 for nb in N)
def induced(p):
    return np.array([idx[sum(1<<p[j] for j in range(22) if w>>j&1)] for w in X],int)
gg=[induced(v) for v in small+[outer]]

# A spanning tree fixes the voltage gauge. Every short cycle must have zero
# voltage in any cover whose distinct vertices over one point are >=8 apart.
def bfs(root):
    par=[-1]*n; par[root]=root
    order=[root]
    for v in order:
        for j in N[v]:
            if par[j]<0: par[j]=v; order.append(j)
    assert len(order)==n
    return par,order
par,order=bfs(0)
edges=[(i,j) for i,nb in enumerate(N) for j in nb if i<j]
chords=[(i,j) for i,j in edges if par[j]!=i and par[i]!=j]
num={e:j for j,e in enumerate(chords)}
zero=(0,0)
def neg(v): return v[1],v[0]
def add(x,y):
    a,b=x; c,d=y
    return (a&~(c|d)) | (c&~(a|b)) | (b&d), (b&~(c|d)) | (d&~(a|b)) | (a&c)
unit={}
for i,j in edges:
    a=(1<<num[i,j],0) if (i,j) in num else zero
    unit[i,j]=a; unit[j,i]=neg(a)
basis={}
def insert(rr):
    a,b=rr
    while a|b:
        i=(a|b).bit_length()-1
        if i not in basis:
            basis[i]=(a,b) if a>>i else (b,a)
            return
        v=basis[i]
        a,b=add((a,b),neg(v) if a>>i else v)
equations=0
for root in range(n):
    path={root:zero}
    front=[root]
    for _ in range(3):
        nxt=[]
        for i in front:
            for j in N[i]:
                if j not in path:
                    path[j]=add(path[i],unit[i,j])
                    nxt.append(j)
        front=nxt
    for i,pi in path.items():
        for j in N[i]:
            if i>=j or j not in path: continue
            row=add(add(pi,unit[i,j]),neg(path[j]))
            if row!=zero:
                equations+=1
                insert(row)
free=sorted(set(range(len(chords)))-set(basis))
print("330-octad quotient: edges, cycle-space dimension, short-cycle rows, GF(3) rank, nullity:",
      len(edges),len(chords),equations,len(basis),len(free),flush=True)

def dot(row,a,b):
    v,w=row
    return ((v&a).bit_count()+(w&b).bit_count()-(v&b).bit_count()-(w&a).bit_count())%3
def solve(f):
    a,b=1<<f,0
    for i,row in sorted(basis.items()):
        t=(-dot(row,a,b))%3
        if t==1: a|=1<<i
        if t==2: b|=1<<i
    assert all(not dot(row,a,b) for row in basis.values())
    return a,b

def components(maps,n):
    if not maps: return np.arange(n)
    v=np.stack(maps,axis=1).astype(np.int32)
    ptr=np.arange(0,v.size+1,v.shape[1],dtype=np.int32)
    return connected_components(csr_matrix((np.ones(v.size,np.int8),v.ravel(),ptr),
                                           shape=(n,n)),directed=False)[1]
def lift(p,w):
    for eps in (1,2):
        f=np.zeros(n,int)
        for j in order[1:]:
            i=par[j]
            f[j]=(f[i]+w[p[i],p[j]]-eps*w[i,j])%3
        if all((f[j]-f[i]-w[p[i],p[j]]+eps*w[i,j])%3==0 for i,j in edges):
            return (3*p[:,None]+(f[:,None]+eps*np.arange(3))%3).ravel()
    return None

tot=Counter()
answers=defaultdict(list)
def screen(pp,tag):
    # For modest degree it is practical to compute every orbital directly.
    # This avoids any assumption that the lifted group is distance-transitive.
    m=len(pp[0])
    raw=components([(p[:,None]*m+p).ravel() for p in pp],m*m).reshape(m,m)
    _,rr,lab=np.unique(raw[0],return_index=True,return_inverse=True)
    rr=np.sort(rr)
    if len(rr)!=raw.max()+1:
        print(tag,"intransitive action; skipped")
        return
    rel=np.empty(len(rr),int)
    rel[raw[0,rr]]=np.arange(len(rr))
    lab=rel[raw]
    r=len(rr)
    print(tag,"degree/rank",m,r,"subdegrees",np.bincount(lab[0]).tolist(),flush=True)
    if not 6<=r<=12: return
    tr=lab[rr,0]
    assert np.array_equal(tr[tr],np.arange(r))
    P=np.empty((r,r,r),int)
    for i,j in enumerate(rr):
        P[:,i,:]=np.bincount(r*lab[j]+lab[0],minlength=r*r).reshape(r,r)
    def layers(T):
        L=np.full(r,-1,int); L[0]=d=0; front=L==0
        while True:
            front=T[front].any(axis=0)&(L<0)
            if not front.any(): return L,d
            d+=1; L[front]=d
    metric=any(tr[i]==i and layers(P[i])[1]==r-1 for i in range(1,r))
    unions=[()]
    for i in range(1,r):
        if i>tr[i]: continue
        atom=tuple(sorted({i,int(tr[i])}))
        unions += [I+atom for I in unions if len(I)+len(atom)<=r-5]
    C=Counter()
    for I in unions[1:]:
        T=P[list(I)].sum(axis=0)
        L,d=layers(T)
        if (L<0).any(): C["disconnected"]+=1; continue
        if d<5: C["short"]+=1; continue
        M=np.stack([T[:,L==j].sum(axis=1) for j in range(d+1)],axis=1)
        B=[M[L==j][0] for j in range(d+1)]
        if any(not (M[L==j]==B[j]).all() for j in range(d+1)):
            C["nonDR"]+=1; continue
        b=tuple(int(B[j][j+1]) for j in range(d))
        c=tuple(int(B[j][j-1]) for j in range(1,d+1))
        C["DR"]+=1
        answers[b,c].append((tag,metric,r,I,rr[list(I)].tolist()))
    print("Source metric?",metric,"unions",len(unions)-1,dict(C),flush=True)
    tot.update(C)

def certify(b,c):
    x=sp.Symbol("x"); d,k=len(b),b[0]
    b,c=b+(0,),(0,)+c
    one=sp.Poly(1,x,domain=sp.QQ)
    lin=lambda v:sp.Poly(x-v,x,domain=sp.QQ)
    u=[one,lin(0).mul_ground(sp.Rational(1,k))]
    prev,chi=one,lin(0)
    for j in range(1,d+1):
        p=lin(k-b[j]-c[j])
        prev,chi=chi,p*chi-b[j-1]*c[j]*prev
        if j<d: u.append((p*u[-1]-c[j]*u[-2]).mul_ground(sp.Rational(1,b[j])))
    iso=chi.intervals(eps=sp.Rational(1,10**12))
    assert len(iso)==d+1 and all(m==1 for _,m in iso)
    box=iso[-2][0]
    def delta(i,j):
        p=i*i*(one-u[j])-j*j*(one-u[i])
        l,h=box
        if l==h: return p.eval(l)
        if p.is_zero or p.gcd(chi).count_roots(l,h): return 0
        while True:
            lo=hi=0
            for z in p.all_coeffs():
                v=lo*l,lo*h,hi*l,hi*h
                lo,hi=min(v)+z,max(v)+z
            if lo>0 or hi<0: return (lo,hi)
            l,h=chi.refine_root(l,h,eps=(h-l)/8)
    return (sp.factor(chi.as_expr()),box,
            [(i,delta(i,d-1),delta(i,d)) for i in range(d//2+1,d-1)],delta(d-1,d))

screen(gg[:-1],"M22 on octads"); screen(gg,"M22:2 on octads")
if len(free)==1:
    a,b=solve(free[0])
    w={ij:dot(row,a,b) for ij,row in unit.items()}
    ll=[lift(p,w) for p in gg]
    assert all(p is not None for p in ll)
    deck=(3*np.arange(n)[:,None]+(np.arange(3)+1)%3).ravel()
    print("Voltage reconstruction: lexicographic oriented chords, masks of +1 and -1:",
          hex(a),hex(b),flush=True)
    screen([deck]+ll[:-1],"triple cover of M22")
    screen([deck]+ll,"triple cover of M22:2")
    # Also test the actual graph without inferring distance-regularity from
    # the covering equations, and measure its same-fiber distance.
    adj=[[3*j+(o+w[i,j])%3 for j in N[i]] for i in range(n) for o in range(3)]
    d=[-1]*(3*n); d[0]=0; front=[0]
    for i in front:
        for j in adj[i]:
            if d[j]<0: d[j]=d[i]+1; front.append(j)
    assert len(front)==3*n
    print("Lift distances to own fiber:",d[:3],"layer sizes:",sorted(Counter(d).items()))
else:
    print("The cycle equations do not single out a unique projective voltage; no cover assumed.")
print("Screen total:",dict(tot))
for (b,c),ids in answers.items():
    print("array",b,c,"sources (action,metric?,rank,relations,reps)",ids,"certificate",certify(b,c))
```
