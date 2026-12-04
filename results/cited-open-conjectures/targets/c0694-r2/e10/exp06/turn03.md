```python
from itertools import permutations, product, combinations
from collections import Counter
from functools import lru_cache
from math import factorial
from fractions import Fraction
import numpy as np

def mul(x,y):
    z=0
    while y:
        if y&1: z^=x
        x=(x<<1)^(11 if x&4 else 0); y>>=1
    return z
def pw(x,n):
    r=1
    for _ in range(n): r=mul(r,x)
    return r
def mob(a,b,c,d,e):
    return tuple(mul(n,pw(h,6)) if h else 8 for n,h in
                 [(mul(a,pw(x,e))^b,mul(c,pw(x,e))^d) for x in range(8)]+[(a,c)])
L={mob(a,b,c,d,e) for a,b,c,d in product(range(8),repeat=4)
   if mul(a,d)!=mul(b,c) for e in (1,2,4)}
id9=tuple(range(9))
def ty(p):
    seen=set(); ans=[]
    for i in range(len(p)):
        if i not in seen:
            j=i; k=0
            while j not in seen:
                seen.add(j); j=p[j]; k+=1
            ans.append(k)
    return tuple(sorted(ans,reverse=True))
@lru_cache(None)
def parts(n,k):
    return ((),) if not n else tuple((i,)+p for i in range(1,min(n,k)+1) for p in parts(n-i,i))
@lru_cache(None)
def chi(lam,cyc):
    if not cyc: return int(not lam)
    r=len(lam); bs=[x+r-i-1 for i,x in enumerate(lam)]; s=0
    for b in bs:
        c=b-cyc[0]
        if c<0 or c in bs: continue
        v=sorted([d for d in bs if d!=b]+[c],reverse=True)
        nu=tuple(x for i,d in enumerate(v) if (x:=d-r+i+1)>0)
        s+=(-1)**sum(c<d<b for d in bs)*chi(nu,cyc[1:])
    return s
prof=Counter(map(ty,L))
lams=[p for p in parts(9,4) if len(p)<=4 and sum(v*chi(p,t) for t,v in prof.items())]
t3=(3,)+(1,)*6
eig={Fraction(168*chi(p,t3),chi(p,(1,)*9)) for p in lams}
print("rectangle restriction, 3-cycle eigenvalues",lams,eig,flush=True)
assert len(eig)==1
a=int(eig.pop())
rep=[]; lab={}
for p in permutations(range(9)):
    if p not in lab and (9-len(ty(p)))%2==0:
        i=len(rep); rep.append(p)
        for l in L: lab[tuple(p[j] for j in l)]=i
assert len(rep)==120
def act(q):
    return [lab[tuple(q[x] for x in p)] for p in rep]
C=np.zeros((120,120),dtype=int)
for u,v,w in combinations(range(9),3):
    for j,k in ((v,w),(w,v)):
        q=list(id9); q[u]=j;q[j]=k;q[k]=u
        C[np.arange(120),act(q)]+=1
assert np.array_equal(C,C.T) and np.all(C.sum(axis=1)==168)
print("fiber eigenvalues",Counter(np.linalg.eigvalsh(C).round().astype(int)),flush=True)
B={tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)^v for x in range(8))
   for a,b,c in permutations(range(1,8),3) if c!=a^b for v in range(8)}
A={tuple(mul(u,x)^v for x in range(8)) for u in range(1,8) for v in range(8)}
I=tuple(range(16))
def comp(p,q): return tuple(q[x] for x in p)
def gens(G):
    S={tuple(range(len(next(iter(G)))))}; F=[]
    for g in sorted(G):
        if g in S: continue
        F.append(g); todo=list(S)
        while todo:
            p=todo.pop()
            for h in F:
                q=comp(p,h)
                if q not in S: S.add(q);todo.append(q)
    return F
bg=gens(B)
def layer(p,q): return p+tuple(8+x for x in q)
def vertical(z): return tuple(i^(8*((z>>(i%8))&1)) for i in I)
def codegens(P):
    return [layer(p,p) for p in bg]+[vertical(z) for z in P]
def mask(xs): return sum(1<<int(i) for i in xs)
@lru_cache(None)
def pts(m): return tuple(i for i in I if m>>i&1)
def maskreps(g):
    seen=set(); keep=[]
    for s in combinations(range(16),9):
        m=mask(s)
        if m in seen: continue
        keep.append(m);seen.add(m); todo=[m]
        while todo:
            for h in g:
                n=mask(h[x] for x in pts(todo.pop())) if False else None
            b=todo.pop()
            for h in g:
                n=mask(h[x] for x in pts(b))
                if n not in seen: seen.add(n);todo.append(n)
    return keep
id8=tuple(range(8))
def stabilizer(m,mode):
    f=pts(65535^m); mov=pts(m)
    if mode=='layers':
        pools=[[p for p in B if all(p[i%8]==i%8 for i in f if i//8==b)] for b in (0,1)]
        group=(layer(p,q) for p,q in product(*pools))
    else:
        xs={i%8 for i in f}
        zz=[z for z in range(256) if not any(z>>i&1 for i in xs) and not z.bit_count()%2]
        group=(comp(layer(p,p),vertical(z)) for p in B if all(p[i]==i for i in xs) for z in zz)
    return [tuple(mov.index(q[x]) for x in mov) for q in group]
def pcheck(M,y,p,e=8):
    mod=p**e
    A=np.column_stack((M,y)).astype(np.int64)%mod
    r=0
    for stage in range(1,e+1):
        for c in range(r,M.shape[1]):
            nz=np.flatnonzero(A[r:,c]%p)
            if not len(nz): continue
            j=r+int(nz[0]); A[[r,j]]=A[[j,r]];A[:,[r,c]]=A[:,[c,r]]
            A[r,r:]=A[r,r:]*pow(int(A[r,r]),-1,mod)%mod
            ids=np.flatnonzero(A[r+1:,r])+r+1
            A[ids,r:]=(A[ids,r:]-A[ids,r,None]*A[r,r:])%mod
            r+=1
        assert not np.any(A[r:,r:-1]%p)
        if np.any(A[r:,-1]%p): return stage
        A[r:,r:]//=p;mod//=p
    return 0
for mode,g,order in [
    ('even flips',codegens([1^(1<<i) for i in range(1,8)]),len(B)*128),
    ('layers',[layer(p,id8) for p in bg]+[layer(id8,p) for p in bg]+[vertical(255)],2*len(B)**2)]:
    baseline=Fraction(order,112*120)
    rhs=(168-a)*baseline
    assert rhs.denominator==1
    masks=maskreps(g); print(mode,'nine-set types',len(masks),'baseline',baseline,'rhs',rhs,flush=True)
    tested=Counter()
    for m in masks:
        Q=stabilizer(m,mode)
        for sign in range(2):
            s=(1,0)+tuple(range(2,9)) if sign else id9
            qr=[comp(comp(s,q),s) for q in Q]
            dsu=np.arange(120)
            for q in gens(qr):
                arr=act(q)
                for i,j in enumerate(arr):
                    while i!=dsu[i]: i=dsu[i]
                    while j!=dsu[j]: j=dsu[j]
                    if i!=j: dsu[max(i,j)]=min(i,j)
            for i in range(120): dsu[i]=dsu[dsu[i]]
            roots,back,cnt=np.unique(dsu,return_inverse=True,return_counts=True)
            assert all(len(Q)%v==0 for v in cnt)
            U=(back[:,None]==np.arange(len(cnt))).astype(int)
            M=((C-a*np.eye(120,dtype=int))[roots]@U)*(len(Q)//cnt)
            y=np.full(len(roots),int(rhs))
            failures=[(p,k) for p in (2,3,5,7) if (k:=pcheck(M,y,p))]
            tested[len(Q),len(cnt),tuple(failures)]+=1
            if failures: print('OBSTRUCTION',mode,hex(m),sign,failures,flush=True)
    print("stabilizer order, orbit count, failures -> multiplicity",sorted(tested.items()),flush=True)
```
