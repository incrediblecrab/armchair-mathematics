```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, lcm, prod
from pathlib import Path
import tempfile
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Ru has a rank-three action with subdegrees 1,1755,2304 and stabilizer
# H=2F4(2), not just its simple derived subgroup. Construct both nontrivial
# H-orbits and exhaust H-classes, including the outer coset.
rng = np.random.default_rng(20261218)
def plus(a,b,t=1):
    return tuple(x+t*y for x,y in zip(a,b))
short = set(product((-1,1),repeat=4))
long = set()
for i in range(4):
    for s in (-2,2):
        v = [0]*4
        v[i]=s
        short.add(tuple(v))
        for j in range(i):
            for t in (-2,2):
                v[j]=t
                long.add(tuple(v))
            v[j]=0
R = short|long
idx = {a:i for i,a in enumerate(sorted(short))}
I = np.array([1<<i for i in range(26)],dtype=np.uint32)
def root(a):
    A=I.copy()
    for b,i in idx.items():
        if b==tuple(-x for x in a):
            d=a[0]
            u=a[1]+d
            v=a[2]+d+u
            z=(a[3]+d+v)//2
            A[i] ^= (1<<idx[a])|((z%2)<<24)|((d%2)<<25)
        else:
            p=0
            while plus(b,a,-p-1) in R:
                p+=1
            k=1
            while plus(b,a,k) in R:
                if comb(p+k,k)%2:
                    A[i]^=1<<idx[plus(b,a,k)]
                k+=1
    for j,h in enumerate(((0,0,0,2),(1,-1,-1,-1)),24):
        if sum(x*y for x,y in zip(a,h))//2%2:
            A[j]^=1<<idx[a]
    return A
def table(a):
    T=np.zeros((4,256),dtype=np.uint32)
    for k in range(4):
        for j in range(1,256):
            bit=j&-j
            i=8*k+bit.bit_length()-1
            T[k,j]=T[k,j-bit]^(a[i] if i<26 else np.uint32(0))
    return T
def apply(t,x):
    return t[0,x&255]^t[1,(x>>8)&255]^t[2,(x>>16)&255]^t[3,x>>24]
def matprod(*aa):
    b=I
    for a in reversed(aa):
        b=apply(table(a),b)
    return b
simple=((0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1))
gg=[]
for sign in (1,-1):
    a,b,c,d=[tuple(sign*x for x in r) for r in simple]
    gg.extend((matprod(root(a),root(d)),matprod(root(b),root(c),root(plus(b,c)))))
lookup=[table(g) for g in gg]
pts=[1<<idx[(2,0,0,0)]]
ix={pts[0]:0}
perms=[]
for v in pts:
    row=[]
    for t in lookup:
        w=int(apply(t,np.uint32(v)))
        if w not in ix:
            ix[w]=len(pts)
            pts.append(w)
        row.append(ix[w])
    perms.append(row)
ps=np.asarray(perms,dtype=np.uint16).T.copy()
n=1755
ident=np.arange(n,dtype=np.uint16)
assert ps.shape==(4,n)
H=PermutationGroup([Permutation(g.tolist()) for g in ps])
nh=int(H.order())
assert nh==35942400
tr=H.basic_transversals
k=min(range(len(tr)+1),key=lambda j:max(prod(map(len,tr[:j])),prod(map(len,tr[j:]))))
def expand(ss):
    a=ident[None,:]
    for s in ss:
        b=np.array([p.array_form for p in s.values()],dtype=np.uint16)
        a=a[:,b].reshape(-1,n)
    return a
def invert(a):
    ai=np.empty_like(a)
    ai[np.arange(len(a))[:,None],a]=ident
    return ai
T,K=expand(tr[:k]),expand(tr[k:])
TI,KI=invert(T),invert(K)
B=np.array(H.base)
it,ik=np.arange(len(T))[:,None],np.arange(len(K))[:,None]
def pack(y):
    return np.ascontiguousarray(y).view("V"+str(2*len(B))).ravel()
def matches(s,x):
    j=np.minimum(np.searchsorted(s,x),len(s)-1)
    return int(np.count_nonzero(s[j]==x))
def signature(g):
    g=g.tolist()
    used=bytearray(len(g))
    cc=Counter()
    for i in range(len(g)):
        j,k=i,0
        while not used[j]:
            used[j]=1
            j=g[j]
            k+=1
        if k:
            cc[k]+=1
    return tuple(sorted(cc.items()))
def power(g,k):
    r=ident
    while k:
        if k&1:
            r=g[r]
        g=g[g]
        k>>=1
    return r
orbs,rows,tried={},{},set()
covered=0
def add(g):
    global covered
    key=g.tobytes()
    if key in tried:
        return
    tried.add(key)
    st=signature(g)
    ts=pack(TI[it,g[T[:,B]]])
    if any(matches(s,ts) for s in orbs.get(st,())):
        return
    orb=np.unique(pack(K[ik,g[KI[:,B]]]))
    assert len(K)%len(orb)==0
    cen=len(K)//len(orb)*matches(orb,ts)
    assert cen and nh%cen==0
    size=nh//cen
    orbs.setdefault(st,[]).append(orb)
    o=lcm(*(k for k,m in st))
    rows[key]=(g,o,dict(st).get(1,0),size)
    covered+=size
    assert covered<=nh
    for j in range(2,o):
        add(power(g,j))
def randg():
    return T[rng.integers(len(T)),K[rng.integers(len(K))]]
add(ident)
for g in ps:
    add(g)
for i in range(8000):
    if covered==nh:
        break
    add(K[rng.integers(len(K))] if i%5==1 else randg())
assert covered==nh
rows=list(rows.values())
print("Ru stabilizer H classes",len(rows),"sum",covered,flush=True)
work=Path(tempfile.mkdtemp(prefix="ru-",dir="."))
np.savez_compressed(work/"H.npz",ps=ps,reps=[r[0] for r in rows],sizes=[r[3] for r in rows])
print("Ru stabilizer artifact:",work.name,flush=True)

# Search for a subgroup of order 7800 via (2,3,13) pairs. The exact
# closure on a base determines its order, independently of this nomination.
def tuple_orbit_size(x,y,limit):
    a=B.astype(np.uint16)[None,:]
    seen={a.tobytes()}
    while len(seen)<=limit:
        nxt=[]
        for g in (x,y):
            b=g[a]
            take=[]
            for i,v in enumerate(b):
                key=v.tobytes()
                if key not in seen:
                    seen.add(key)
                    take.append(i)
            if take:
                nxt.append(b[take])
        if not nxt:
            return len(seen)
        a=np.concatenate(nxt)
    return len(seen)
two=[g for g,o,f,s in rows if o==2]
three=[g for g,o,f,s in rows if o==3]
def findK():
    for _ in range(2000):
        for x in two:
            for z in three:
                t=randg()
                y=t[z[np.argsort(t)]]
                xy=x[y]
                if not np.array_equal(power(xy,13),ident):
                    continue
                # Orders 8,10,16 cannot occur in PSL2(25).
                w=ident
                good=True
                for _ in range(8):
                    for j in rng.integers(3,size=8):
                        w=(x if j==0 else y)[w]
                    if not np.array_equal(power(w,780),ident):
                        good=False
                        break
                if good and tuple_orbit_size(x,y,7800)==7800:
                    return x,y
    raise ArithmeticError("order-7800 subgroup not found")
x,y=findK()
left=set(range(n))
cells=[]
while left:
    orb=[min(left)]
    left.remove(orb[0])
    for i in orb:
        for j in (int(x[i]),int(y[i])):
            if j in left:
                left.remove(j)
                orb.append(j)
    cells.append(np.array(sorted(orb),dtype=np.uint16))
print("Order-7800 subgroup orbits:",list(map(len,cells)),flush=True)

def subset_orbit(seed):
    a=[seed]
    ix={seed.tobytes():0}
    for v in a:
        for w in np.sort(ps[:,v],axis=1):
            key=w.tobytes()
            if key not in ix:
                if len(a)==2304:
                    return None
                ix[key]=len(a)
                a.append(w)
    return np.array(a) if len(a)==2304 else None
A=None
for s in sorted({len(c) for c in cells}):
    seed=np.sort(np.concatenate([c for c in cells if len(c)==s]))
    if len(seed)<n:
        A=subset_orbit(seed)
        if A is not None:
            break
if A is None:
    for seed in sorted(cells,key=len):
        A=subset_orbit(seed)
        if A is not None:
            break
assert A is not None
assert nh//len(A)==15600
print("Degree-2304 orbit of subsets of size",A.shape[1],"stabilizer order",nh//len(A),flush=True)

# Standard Ru rank-three subdegrees determine these actions: the Tits
# maximal-subgroup list has only index 1755 and 2304 overgroups at the
# required orders, each in a single class, and none of index 1152.
hist=Counter()
d0=d1=0
for g,o,f,size in rows:
    nf=int(np.count_nonzero(np.all(np.sort(g[A],axis=1)==A,axis=1)))
    hist[1+f+nf]+=size
    d0+=(f==0)*size
    d1+=(nf==0)*size
assert sum(hist.values())==nh
assert sum(f*s for f,s in hist.items())==3*nh
nru=4060
N=nru*nh
freq={f:Fraction(nru*s,f) for f,s in hist.items()}
assert all(v.denominator==1 for v in freq.values())
D=N-int(sum(freq.values()))
assert sum(f*v for f,v in freq.items())==N
assert sum(f*f*v for f,v in freq.items())==3*N
print("H subaction derangement counts:",d0,d1)
print("Ru stabilizer histogram:",sorted(hist.items()))
print("Ru degree 4060 order",N,"D",D,"delta",Fraction(D,N),"margin",325*D-89*N)
```
