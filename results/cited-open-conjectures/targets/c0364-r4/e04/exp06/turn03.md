```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement as cwr, permutations, product
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

start = monotonic()
N = 7

def partitions(n, cap, r):
    if not n:
        yield ()
    elif r:
        for a in range(min(n,cap), (n+r-1)//r-1, -1):
            for p in partitions(n-a,a,r-1):
                yield (a,)+p

P = [list(partitions(n,n,N)) for n in range(29)]
B = [np.array([p+(0,)*(N-len(p)) for p in ps],dtype=np.int16) for ps in P]
nonrect = [np.array([len(set(p))>1 for p in ps]) for ps in P]

@cache
def strip(n,t):
    p,q = B[n],B[n-t]
    v = np.ones((len(p),len(q)),dtype=bool)
    for i in range(N):
        v &= p[:,i,None]>=q[:,i]
        if i+1<N:
            v &= q[:,i]>=p[:,i+1,None]
    return csr_matrix(v,dtype=np.int64)

@cache
def kostka(w):
    if not w:
        return np.ones(1,dtype=np.int64)
    return strip(sum(w),w[-1]) @ kostka(w[:-1])

def boundaries(bs):
    rows,ov = [],[]
    for b in bs:
        if rows:
            ov.append(0)
        rows.extend(b[::2])
        ov.extend(b[1::2])
    la,nu = [0]*len(rows),[0]*len(rows)
    nu[-1] = rows[-1]
    for i in reversed(range(len(rows)-1)):
        la[i] = nu[i+1]-ov[i]
        nu[i] = la[i]+rows[i]
    return tuple(la),tuple(nu)

@cache
def local(b):
    la,nu = boundaries((b,))
    ans = []
    for pi in permutations(range(len(la))):
        w = tuple(nu[i]-la[j]+j-i for i,j in enumerate(pi))
        if min(w)>=0:
            s = (-1)**sum(x>y for i,x in enumerate(pi) for y in pi[i+1:])
            ans.append((s,w))
    return ans

R = range(1,5)
sing = [(a,) for a in R]
pairs = [(a,o,b) for a in R for b in R if a<=b for o in range(1,a+1)]

def families():
    for k in (2,3):
        for p in cwr(pairs,k):
            for s in cwr(sing,7-2*k):
                yield k-2,p+s
    for a,b,c in product(R,repeat=3):
        for o in range(1,min(a,b)+1):
            for u in range(1,min(b,c)+1):
                t = (a,o,b,u,c)
                if t<=t[::-1]:
                    for s in cwr(sing,4):
                        yield 2,(t,)+s

X,kind = [],[]
for k,bs in families():
    la,nu = boundaries(bs)
    n = sum(nu)-sum(la)
    v = np.zeros(len(P[n]),dtype=np.int64)
    for term in product(*(local(b) for b in bs)):
        s,w = 1,[]
        for sign,weight in term:
            s *= sign
            w.extend(x for x in weight if x)
        v += s*kostka(tuple(sorted(w,reverse=True)))
    for i in np.flatnonzero((v==3)&nonrect[n]):
        mu = P[n][i]
        X.append(la+mu+(0,)*(7-len(mu))+nu)
        kind.append(k)
X = np.array(X,dtype=np.int16)
kind = np.array(kind,dtype=np.int8)
assert list(np.bincount(kind))==[18010,57126,20487]
kostka.cache_clear()
strip.cache_clear()
print("regenerated base-three triples:",len(X),"seconds",round(monotonic()-start,1),flush=True)

# The 63 rhombus slacks are A*u+D*x with u the 15 interior hive labels.
# Any nonnegative integer y with y*A=0 and y*D*x=0 forces every rhombus
# in its support to be flat throughout this triple's real hive polytope.
V = [(i,j) for i in range(8) for j in range(8-i)]
interior = [v for v in V if min(v)>0 and sum(v)<7]
L = {}
for i,j in V:
    v = np.zeros(36,dtype=np.int64)
    if (i,j) in interior:
        v[interior.index((i,j))] = 1
    elif j==0:
        v[15:15+i] = 1
    elif i==0:
        v[29:29+j] = 1
    else:
        v[15:22+j] = 1
    L[i,j] = v

def adjacent(v,w):
    return (v[0]-w[0],v[1]-w[1]) in {(0,1),(1,0),(-1,1),(0,-1),(-1,0),(1,-1)}

mat = []
for v,w in combinations(V,2):
    if adjacent(v,w):
        opp = [z for z in V if adjacent(z,v) and adjacent(z,w)]
        if len(opp)==2:
            mat.append(L[v]+L[w]-L[opp[0]]-L[opp[1]])
mat = np.array(mat)
A,D = mat[:,:15].copy(),mat[:,15:].copy()
assert A.shape==(63,15)
trace = np.array([1]*14+[-1]*7,dtype=np.int64)
assert not (X@trace).any()
Dr = D[:,:-1]+D[:,-1,None]*trace[:-1]
E = np.vstack((A.T,Dr.T))

@cache
def small_lr(a,b,c):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return 0
    cells = [(i,j) for i in range(len(c)) for j in reversed(range(a[i],c[i]))]
    used,T = [0]*len(b),{}
    def go(t):
        if t==len(cells):
            return 1
        i,j = cells[t]
        count = 0
        for z in range(len(b)):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]):
                continue
            if z<=T.get((i-1,j),-1) or z>T.get((i,j+1),len(b)):
                continue
            used[z]+=1
            T[i,j]=z
            count+=go(t+1)
            del T[i,j]
            used[z]-=1
        return count
    return go(0)

forms = set()
def add(I,J,K):
    f = [0]*21
    for j in I: f[j]=1
    for j in J: f[7+j]=1
    for j in K: f[14+j]=-1
    forms.add(tuple(f))

def dual(I):
    return tuple(6-j for j in range(7) if j not in I)

for r in (1,2,3):
    subs = list(combinations(range(7),r))
    part = {I:tuple(i-j for j,i in reversed(list(enumerate(I)))) for I in subs}
    for I,J,K in product(subs,repeat=3):
        if small_lr(part[I],part[J],part[K])==1:
            add(I,J,K)
            add(dual(I),dual(J),dual(K))
for off in (0,7,14):
    for j in range(6):
        f = [0]*21
        f[off+j],f[off+j+1]=1,-1
        forms.add(tuple(f))
F = np.array(sorted(forms),dtype=np.int16)

def mask(v):
    return sum(1<<int(i) for i in np.flatnonzero(v))

# Seek reusable certificates whose boundary evaluation is one Horn or
# dominance slack. Neither the completeness of that list nor a numerical
# LP result is assumed: each accepted integer identity is checked.
Ys = np.zeros((len(F),63),dtype=np.int64)
fm = np.zeros(len(F),dtype=np.uint64)
for j,f in enumerate(F):
    rhs = np.r_[np.zeros(15,dtype=np.int64),f[:-1]+int(f[-1])*trace[:-1]]
    res = linprog(np.ones(63),A_eq=E,b_eq=rhs,bounds=(0,None),method="highs")
    if res.success:
        for den in (1,2,3,4,6,12,24,60,120,420):
            y = np.rint(den*res.x).astype(np.int64)
            if min(y)>=0 and np.array_equal(E@y,den*rhs):
                Ys[j]=y
                fm[j]=mask(y)
                break
print("exact reusable boundary identities",int((fm!=0).sum()),"/",len(F),
      "seconds",round(monotonic()-start,1),flush=True)

rowbits = [sum((int(z)%2)<<j for j,z in enumerate(row)) for row in A]
@cache
def ranklower(m):
    ids = [i for i in range(63) if m>>i&1]
    piv = {}
    for i in ids:
        r = rowbits[i]
        while r:
            j = r.bit_length()-1
            if j not in piv:
                piv[j]=r
                break
            r ^= piv[j]
    if len(piv)>=13:
        return len(piv)
    a = A[ids,:].copy()%101
    rank = 0
    for j in range(15):
        nz = np.flatnonzero(a[rank:,j])
        if not len(nz): continue
        p = rank+int(nz[0])
        a[[rank,p]]=a[[p,rank]]
        a[rank]=(a[rank]*pow(int(a[rank,j]),-1,101))%101
        a[rank+1:]=(a[rank+1:]-a[rank+1:,j,None]*a[rank])%101
        rank+=1
    return max(rank,len(piv))

upper = np.zeros(len(X),dtype=np.int8)
pending = {}
FT = F.T.copy()
for i in range(0,len(X),256):
    zero = X[i:i+256]@FT==0
    mm = np.bitwise_or.reduce(np.where(zero,fm,np.uint64(0)),axis=1)
    for j,m in enumerate(mm):
        d = 15-ranklower(int(m))
        upper[i+j]=d
        if d>2:
            key = np.packbits(zero[j]).tobytes()
            if key not in pending:
                pending[key]=(int(m),[])
            pending[key][1].append(i+j)
print("bounds from reusable identities",dict(Counter(map(int,upper))),
      "pending groups",len(pending),"seconds",round(monotonic()-start,1),flush=True)

def extend(x,m):
    b = D@x
    eq = np.vstack((A.T,b/max(1,max(abs(b)))))
    rays = []
    while ranklower(m)<13:
        c = np.array([0 if m>>i&1 else -1 for i in range(63)])
        res = linprog(c,A_eq=eq,b_eq=np.zeros(16),bounds=(0,1),method="highs")
        if not res.success or res.fun>-.01:
            break
        for den in (1,2,3,4,5,6,8,10,12,24,30,60,120,420,2520):
            y = np.rint(den*res.x).astype(np.int64)
            if min(y)>=0 and not (y@A).any() and int(y@b)==0 and mask(y)&~m:
                m |= mask(y)
                rays.append(y)
                break
        else:
            break
    return m,rays

# A nonnegative identity vanishing on a sum of feasible boundaries
# vanishes on each summand, since each summand's hive slacks are nonnegative.
done = 0
for m,ids in sorted(pending.values(),key=lambda g:-len(g[1])):
    if monotonic()-start>257: break
    x = X[ids].sum(axis=0,dtype=np.int64)
    m,ys = extend(x,m)
    for y in ys:
        assert not (X[ids]@(y@D)).any()
    upper[ids] = 15-ranklower(m)
    done+=1

for k,name in enumerate(("two pairs","three pairs","adjacent overlaps")):
    sel = kind==k
    print(name,"exact upper bounds",dict(sorted(Counter(map(int,upper[sel])).items())),
          "all-scale certified using prior H2",int((sel & (upper<=2)).sum()),"/",int(sel.sum()))
print("processed pending groups",done,"/",len(pending))
for i in np.flatnonzero(upper>2)[:3]:
    print("unresolved",X[i].tolist(),"upper bound",int(upper[i]))

x = np.array([12,12,8,8,4,4,0, 16,6,4,2,0,0,0, 16,16,12,12,8,8,4],dtype=np.int64)
y = Ys[F@x==0].sum(axis=0)
m,ys = extend(x,mask(y))
for t in ys: y+=t
if y.any(): y//=np.gcd.reduce(y)
assert min(y)>=0 and not (y@A).any() and int(y@D@x)==0
print("three-pair high-cancellation witness: y =",y.tolist(),
      "support rank at least",ranklower(mask(y)),"seconds",round(monotonic()-start,1))
```
