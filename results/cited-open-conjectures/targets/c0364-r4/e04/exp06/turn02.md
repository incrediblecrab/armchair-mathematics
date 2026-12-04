```python
from pathlib import Path
from itertools import combinations
from functools import cache
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
from time import monotonic
import gzip, json
import numpy as np
from scipy.optimize import linprog

start = monotonic()
out = Path("/tmp/ktt7-w4djr43r")
N = 7

def boundaries(bs):
    rows, ov = [], []
    for b in bs:
        if rows:
            ov.append(0)
        rows.extend(b[::2])
        ov.extend(b[1::2])
    la, nu = [0]*N, [0]*N
    nu[-1] = rows[-1]
    for i in reversed(range(N-1)):
        la[i] = nu[i+1]-ov[i]
        nu[i] = la[i]+rows[i]
    return la, nu

# For the triples retained by the signed Kostka screen, certify the degree
# of that same signed sum. H(0), H(1), H(2) suffice if the degree is <=2.
X, H2, kind = [], [], []
names = ["2pairs","3pairs","triple"]
with gzip.open(out/"base.jsonl.gz","rt") as f, gzip.open(out/"scale2.jsonl.gz","rt") as g:
    for s,t in zip(f,g,strict=True):
        k, bs, mus = json.loads(s)
        vals = json.loads(t)
        la,nu = boundaries(bs)
        for mu,h in zip(mus, vals, strict=True):
            X.append(la+mu+[0]*(N-len(mu))+nu)
            H2.append(h)
            kind.append(names.index(k))
X = np.asarray(X, dtype=np.int16)
H2 = np.array(H2, dtype=np.int8)
kind = np.array(kind, dtype=np.int8)
print("loaded", len(X), "base-three triples", flush=True)

# Form hive rhombus slacks A*u+D*x, x=(lambda,mu,nu) and u the 15
# unknown interior hive labels. Every shared unit edge is a short diagonal.
V = [(i,j) for i in range(N+1) for j in range(N+1-i)]
internal = [v for v in V if min(v)>0 and sum(v)<N]
L = {}
for i,j in V:
    v = np.zeros(len(internal)+3*N, dtype=np.int64)
    off = len(internal)
    if (i,j) in internal:
        v[internal.index((i,j))] = 1
    elif j == 0:
        v[off:off+i] = 1
    elif i == 0:
        v[off+2*N:off+2*N+j] = 1
    else:
        v[off:off+N+j] = 1
    L[i,j] = v

def neighbors(v,w):
    i,j = v
    a,b = w
    return (i-a,j-b) in {(0,1),(1,0),(-1,1),(0,-1),(-1,0),(1,-1)}

mat = []
for v,w in combinations(V,2):
    if neighbors(v,w):
        opp = [z for z in V if neighbors(z,v) and neighbors(z,w)]
        if len(opp)==2:
            mat.append(L[v]+L[w]-L[opp[0]]-L[opp[1]])
mat = np.array(mat)
A, D = mat[:,:len(internal)].copy(), mat[:,len(internal):].copy()
assert A.shape==(63,15)

# Group triples to share degree certificates. Subset-sum equalities are
# only a grouping heuristic: no Horn factorization or completeness claim
# is needed. A certificate on the sum certifies each feasible summand.
@cache
def small_lr(a,b,c):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return 0
    cells = [(i,j) for i in range(len(c)) for j in reversed(range(a[i],c[i]))]
    used, entries = [0]*len(b), {}
    def go(t):
        if t==len(cells):
            return 1
        i,j = cells[t]
        total = 0
        for z in range(len(b)):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]):
                continue
            if z<=entries.get((i-1,j),-1) or z>entries.get((i,j+1),len(b)):
                continue
            used[z]+=1
            entries[i,j]=z
            total+=go(t+1)
            del entries[i,j]
            used[z]-=1
        return total
    return go(0)

forms = []
def addform(I,J,K):
    f = [0]*(3*N)
    for t in I: f[t]=1
    for t in J: f[N+t]=1
    for t in K: f[2*N+t]=-1
    forms.append(f)
def dual(I):
    return tuple(N-1-j for j in range(N) if j not in I)
for r in range(1,4):
    subs = list(combinations(range(N),r))
    def part(I):
        return tuple(i-j for j,i in reversed(list(enumerate(I))))
    for I in subs:
        for J in subs:
            for K in subs:
                if small_lr(part(I),part(J),part(K))==1:
                    addform(I,J,K)
                    addform(dual(I),dual(J),dual(K))
for off in (0,N,2*N):
    for j in range(N-1):
        f = [0]*(3*N)
        f[off+j],f[off+j+1]=1,-1
        forms.append(f)
F = np.array(forms, dtype=np.int16).T.copy()
groups = {}
gid = np.empty(len(X),dtype=np.int32)
for i in range(0,len(X),256):
    bit = np.packbits((X[i:i+256]@F)==0,axis=1)
    for j,row in enumerate(bit):
        key = row.tobytes()
        gid[i+j] = groups.setdefault(key,len(groups))
ng = len(groups)
del groups
S = np.zeros((ng,3*N),dtype=np.int64)
np.add.at(S,gid,X)
freq = np.bincount(gid)
print("grouping forms", F.shape[1], "groups", ng, "seconds", round(monotonic()-start,1),flush=True)

@cache
def rank_bound(mask):
    ids = [i for i in range(63) if (mask>>i)&1]
    m = A[ids,:].copy() % 101
    r = 0
    for j in range(15):
        nz = np.flatnonzero(m[r:,j])
        if not len(nz): continue
        p = r+int(nz[0])
        m[[r,p]]=m[[p,r]]
        m[r] = (m[r]*pow(int(m[r,j]),-1,101))%101
        m[r+1:] = (m[r+1:] - m[r+1:,j,None]*m[r])%101
        r+=1
    return r

def exact_ray(y,b):
    # The floating-point LP proposes, but never certifies, the multiplier.
    for den in (1,2,3,4,6,12,24,60,120,420,2520):
        v = np.rint(den*y).astype(np.int64)
        if min(v)>=0 and max(v)>0 and not (v@A).any() and int(v@b)==0:
            return v
    qs = [Fraction(float(t)).limit_denominator(10000) for t in y]
    den = lcm(*(q.denominator for q in qs))
    v = np.array([int(t*den) for t in qs],dtype=object)
    if min(v)>=0 and max(v)>0 and not (v@A).any() and v@b==0:
        return v
    return None

def certify(x):
    b = D@x
    c = np.ones(63)
    mask = 0
    rays = []
    E = np.vstack((A.T,b/(max(abs(b)) or 1)))
    while True:
        res = linprog(-c,A_eq=E,b_eq=np.zeros(16),bounds=(0,1),method="highs")
        if not res.success: return 15-rank_bound(mask), rays, "lp"
        if -res.fun < 0.1: return 15-rank_bound(mask), rays, "exhausted"
        v = exact_ray(res.x,b)
        if v is None: return 15-rank_bound(mask), rays, "round"
        ids = np.flatnonzero(v)
        newmask = mask | sum(1<<int(i) for i in ids)
        if newmask==mask: return 15-rank_bound(mask), rays, "stalled"
        mask = newmask
        rays.append([(int(i),int(v[i])) for i in ids])
        d = 15-rank_bound(mask)
        if d<=2: return d, rays, "ok"
        c[ids]=0

np.savez_compressed(out/"groups.npz",X=X,H2=H2,kind=kind,gid=gid,S=S,A=A,D=D)
stats = Counter()
ds = np.full(ng,99,dtype=np.int8)
with gzip.open(out/"degree-certificates.jsonl.gz","wt",compresslevel=2) as f:
    for g in np.argsort(-freq):
        g = int(g)
        d,rays,status = certify(S[g])
        ds[g] = d
        stats[status,d] += int(freq[g])
        f.write(json.dumps([g,d,status,rays],separators=(",",":"))+"\n")
        if monotonic()-start>244: break
np.save(out/"degree-bounds.npy",ds)
print("exact upper degree bounds, weighted by triples:",dict(stats),
      "unprocessed",int((ds[gid]==99).sum()),flush=True)
for k,name in enumerate(names):
    for h in (5,6):
        sel=(kind==k)&(H2==h)
        print(name,"H2",h,"all-scale certified",int((sel & (ds[gid]<=2)).sum()),"of",int(sel.sum()))
print("seconds",round(monotonic()-start,1))
```
