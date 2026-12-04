```python
from itertools import product, combinations
from collections import defaultdict
from time import monotonic
import numpy as np

# Search the full one-trade neighborhood of the 148 table on 16 bits.
# After each uphill move recompute that neighborhood; on a plateau
# try unused zero-gain trades. Keep every coefficient in {-1,0,1}.
t0 = monotonic()
rng = np.random.default_rng(4132026)
n = 16
U = (1 << n)-1
X = np.arange(U+1, dtype=np.int32)
pc = np.array([i.bit_count() for i in range(U+1)], dtype=np.int32)
groups = (7,56,64,128,1792)
g = (3,3,1,1,3)
K = list(product(*(range(a+1) for a in g)))
anti = lambda k: tuple(a-b for a,b in zip(g,k))
R = [k for k in K if k < anti(k)]
mask = int('eee6eee0e8808880dff0d0094000d000',16)
lookup = {}
for i,k in enumerate(R):
    lookup[k] = 1-2*((mask>>i)&1)
    lookup[anti(k)] = -lookup[k]
F = np.array([lookup[k] for k in zip(*(pc[X&m] for m in groups))],dtype=np.int8)

def walsh(f):
    a = f.astype(np.int32)
    j = 1
    while j<len(a):
        b=a.reshape(-1,2*j)
        u=b[:,:j].copy()
        b[:,:j]=u+b[:,j:]
        b[:,j:]=u-b[:,j:]
        j*=2
    return a

# Recover the exact previously used pin columns, to forbid using one twice.
Y = X[:2048]
neutral = np.where(pc[Y&127]<=3,1,-1)
neutral[(((Y&63)==7)|((Y&63)==56)) & (((Y>>6)^(Y>>7))%2==1)] *= -1
D=(neutral-F[:2048])//2
initial=set()
for k in (7,5,4,3,2,1,0):
    a=walsh(D)
    odd=(k==7)
    step=(2048>>k)*(2 if odd else 1)
    layer=sorted(((abs(int(a[s])//step),int(s),int(np.sign(a[s])))
                  for s in np.flatnonzero((pc[:2048]==k)&(a!=0))),reverse=True)
    for cnt,s,d in layer:
        pats=Y[((Y&s)==Y)&((Y<(Y^s)) if odd else True)]
        coeff=d*(1-2*(pc[pats]%2))
        sums=np.bincount(Y&s,weights=D,minlength=2048).astype(int)
        score=coeff*(sums[pats]-sums[pats^s] if odd else sums[pats])
        for h in np.argsort(-score,kind='stable')[:cnt]:
            p,c=int(pats[h]),int(coeff[h])
            D[(Y&s)==p]-=c
            if odd: D[(Y&s)==(p^s)]+=c
            s1=s if odd else s|2048
            initial.add((s1,0,min(p,p^s1)))
assert not np.any(D) and len(initial)==202
# Original neutral pair swap (six pins, free pair 6,7).
initial.add((255,192,min(7,56)))

S=[X[pc==k] for k in range(n+1)]
idx=np.empty(U+1,dtype=np.int32)
for ss in S: idx[ss]=np.arange(len(ss))
batches={}
for k in range(1,n):
    bit=(U^S[k]) & -(U^S[k])
    batches[k]=[]
    for r in range(k+1):
        ids=np.flatnonzero(bit==1<<r)
        if len(ids):
            batches[k].append((r,ids,idx[S[k][ids]|(1<<r)]))

def marginals(f):
    # A[s,p] is true iff the whole pin face (x&s)=p has value +1.
    a=(f==1)[None,:]
    small={}
    for k in reversed(range(1,n)):
        b=np.empty((len(S[k]),1<<k),dtype=bool)
        for r,ii,jj in batches[k]:
            v=a[jj].reshape(len(ii),1<<(k-r),2,1<<r)
            b[ii]=(v[:,:,0,:]&v[:,:,1,:]).reshape(len(ii),1<<k)
        if k<=8: small[k]=np.ascontiguousarray(b.T)
        a=b
    return small

def spread(s,p):
    z=0
    while s:
        b=s&-s
        if p&1:z|=b
        s^=b
        p>>=1
    return z

templates=defaultdict(list)
for k in range(1,9):
    full=(1<<k)-1
    xs=np.arange(full+1)
    if k<=7:
        for j in range((k+1)//2,k+1):
            gain=256*(2*j-k)//(1<<k)
            templates[gain].append((k,0,xs[pc[xs]==j]))
    if k>=3:
        for i,j in combinations(range(k),2):
            pair=(1<<i)|(1<<j)
            rest=full^pair
            # A legal pair move has two positive faces p and p xor rest,
            # and two negative antipodes. Count each signed move just once.
            for w in (1,2):
                pats=xs[(pc[xs&pair]==w)&(xs<(xs^rest))]
                templates[(w-1)*(1024>>k)].append((k,pair,pats))
gains=sorted(templates,reverse=True)

def pick(f,used,first=False):
    a=marginals(f)
    for gain in gains:
        tt=templates[gain]
        for h in rng.permutation(len(tt)):
            k,pair,pats=tt[h]
            val=a[k][pats]
            if pair: val &= a[k][pats^((1<<k)-1)^pair]
            ii,jj=np.nonzero(val)
            if not len(ii): continue
            for v in rng.permutation(len(ii)):
                s=int(S[k][jj[v]])
                p=spread(s,int(pats[ii[v]]))
                q=spread(s,pair)
                canon=min(p,p^s) if q==0 else min(p&(s^q),(p^s)&(s^q))
                # For a pair its relation (+/-) is also part of the column.
                key=(s,q,canon) if not q or (p&q).bit_count()==1 else (s,q,canon,-1)
                if key in used: continue
                return gain,(s,p,q),key
    return None

def apply(f,move):
    s,p,q=move
    y=X&s
    up=(y==p)
    if q: up|=(y==(p^s^q))
    assert np.all(f[up]==1) and not np.any(up&up[::-1])
    out=f.copy()
    out[up]=-1
    out[up[::-1]]=1
    return out

z=16-2*pc
def objective(f):
    a=int(z@f)
    assert a%1024==0
    return a//1024
def check(f):
    a=walsh(f)
    assert np.all(abs(f)==1) and np.all(f[::-1]==-f) and not np.any(a[pc>7])
    singles=a[1<<np.arange(16)]
    assert not np.any(singles%1024) and sum(singles)//1024==objective(f)
    return list(singles//1024)

best=objective(F)
assert best==148
bestf=F.copy()
bestpath=[]
f=F.copy()
path=[]
used=set(initial)
steps=0
plateau=0
first=True
while monotonic()-t0<244 and best<170:
    move=pick(f,used)
    if move is None: break
    gain,m,key=move
    if first:
        print('exact max gain from 148 among unused pin/one-pair trades',gain,flush=True)
        first=False
    f1=apply(f,m)
    assert objective(f1)==objective(f)+gain
    f=f1
    used.add(key)
    path.append((m,key))
    steps+=1
    plateau=plateau+1 if gain==0 else 0
    if objective(f)>best:
        best=objective(f)
        bestf=f.copy()
        bestpath=path.copy()
        print('new 64L',best,'moves beyond 202',len(path),'step',steps,
              'seconds',round(monotonic()-t0,1),flush=True)
    if plateau>=8:
        f=bestf.copy()
        path=bestpath.copy()
        used=initial|{key for m,key in path}
        plateau=0
print('steps',steps,'best 64L',best,'scaled singles',check(bestf))
print('witness (support, positive pattern, free pair or zero)',[m for m,key in bestpath])
```
