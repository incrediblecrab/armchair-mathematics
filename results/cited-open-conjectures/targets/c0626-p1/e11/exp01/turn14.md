```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations
from math import comb, gcd
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Remaining spectrum: seven distinct doubled points, sixteen other singles.
# Test whether an augmented zero in any given occupancy profile is possible
# at all. Both sides of a zero partition are zero. Each side inherits the
# forbidden lengths directly AND after adjoining the whole opposite side.
# Recurse on strictly smaller zero partitions. Use an affine flag of cap
# fibers for the Fourier test on each resulting subproblem.
start=monotonic()
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def comps(n):
    return [(n-i-j,i,j) for i in range(n+1) for j in range(n-i+1)]
@lru_cache(None)
def hist(d,s):
    out=[]
    for p in comps(d):
        if p!=tuple(sorted(p)): continue
        stab=[u for u in permutations(range(3)) if tuple(p[j] for j in u)==p]
        for w in comps(s):
            if all(w<=tuple(w[j] for j in u) for u in stab): out.append((p,w))
    return tuple(out)
@lru_cache(None)
def four(p,w):
    A={(0,0):(1,0,0)}
    for t,b in enumerate(p):
        for _ in range(b):
            N={}
            for (i,j),v in A.items():
                for h,k,z in ((i,j,0),(i+1,j,t),(i,j+1,2*t)):
                    u=N.setdefault((h,k),[0,0,0])
                    for l in range(3): u[(l+z)%3]+=v[l]
            A=N
    W=[(1,0,0)]
    for t,b in enumerate(w):
        for _ in range(b):
            W.append((0,0,0))
            for j in range(len(W)-1,0,-1):
                W[j]=tuple(W[j][l]+W[j-1][(l-t)%3] for l in range(3))
    return A,W

# Exact tables for rank <=3, made once for ALL forbidden-length masks.
small=defaultdict(set)
for r in range(4):
    v=np.indices((3,)*r,dtype=np.int16).reshape(r,3**r).T if r else np.empty((1,0),int)
    pw=3**np.arange(r,dtype=int)
    diff=((v[:,None,:]-v[None,:,:])%3)@pw
    third=((-v[:,None,:]-v[None,:,:])%3)@pw
    frame=(0,)+tuple(map(int,pw))
    def record(xs,B):
        def run(j,d,A,total):
            key=(d,len(xs)-d,int(A[0]) & sum(1<<l for l in range(3,31,3)))
            for R in range(r,4):
                small[R,False].add(key)
                if not total.any(): small[R,True].add(key)
            if d<7:
                for i in range(j,len(xs)):
                    x=xs[i]
                    run(i+1,d+1,A|(A[diff[:,x]]<<1),(total+v[x])%3)
        run(0,0,B,v[list(xs)].sum(0)%3)
    def walk(xs,can,A):
        record(xs,A)
        for j,x in enumerate(can):
            ban=set(third[x,list(xs)])
            walk(xs+(x,),[y for y in can[j+1:] if y not in ban],A|(A[diff[:,x]]<<1))
    ban=set(frame)|{int(third[x,y]) for x in frame for y in frame if x!=y}
    B=np.zeros(len(v),np.int64); B[0]=1
    for x in frame: B|=B[diff[:,x]]<<1
    walk(frame,[x for x in range(len(v)) if x not in ban],B)
smallidx=defaultdict(list)
for (r,t),entries in small.items():
    for d,s,z in entries: smallidx[r,t,d,s].append(z)
def mask(F): return sum(1<<j for j in F)

stats=Counter()
def lp(r,d,s,F,prev,total,extra=(),core=None):
    n=2*d+s; dirs=(3**r-1)//2
    H=[(p,w) for p,w in hist(d,s) if all(b<=prev[a] for a,b in zip(p,w)) and
       (not total or (2*(p[1]-p[2])+w[1]-w[2])%3==0)]
    if not H: return False
    A=[]; b=[]
    def add(vals,y):
        vals=list(map(int,vals)); y=int(y); g=abs(y)
        for x in vals: g=gcd(g,abs(x))
        if g: A.append([x//g for x in vals]); b.append(y//g)
    add([1]*len(H),dirs)
    if core is not None:
        for h in sorted(set(core)|{p for p,w in H}):
            add([int(p==h) for p,w in H],core.get(h,0))
    for k in (2,3):
        ways=(3**(r+1-k)-1)//2
        for i in range(k+1):
            j=k-i
            if i<=d and j<=s:
                add([sum(C(u,i)*C(z,j) for u,z in zip(p,w)) for p,w in H],
                    C(d,i)*C(s,j)*ways)
    bad=set(extra)
    for l in F:
        if total and n-l in F and 2*l>n: continue
        for i in range(d+1):
            for j in range(d-i+1):
                k=l-i-2*j
                if 0<=k<=s: bad.add((i,j,k))
    for i,j,k in sorted(bad):
        ways=C(d,i)*C(d-i,j)*C(s,k)
        add([3*sum(v[u]*z[-u%3] for u in range(3))-ways
             for p,w in H for a,bw in [four(p,w)] for v,z in [(a[i,j],bw[k])]],-ways)
    A=np.asarray(A,np.int64); b=np.asarray(b,np.int64)
    sc=np.maximum(1,np.maximum(np.max(abs(A),axis=1),abs(b)))
    M=A/sc[:,None]; y=b/sc
    z=linprog(np.zeros(len(H)),A_eq=M,b_eq=y,bounds=(0,None),method="highs")
    stats["relaxations"]+=1
    if z.success: return True
    z=linprog(y,A_ub=-M.T,b_ub=np.zeros(len(H)),bounds=(-1,1),method="highs")
    if not z.success:
        stats["unverified"]+=1
        return True
    den=10**14
    w=[round(float(t)*den) for t in z.x/sc]
    # Python integers: including rounding error, 0 <= sum h_j(A^T w)_j
    # shifted by its column minimum, whereas w.b would be strictly less.
    rows=A.tolist(); target=sum(t*int(v) for t,v in zip(w,b))
    gap=target-dirs*min(sum(t*row[j] for t,row in zip(w,rows)) for j in range(len(H)))
    if gap<0:
        stats["exact Farkas"]+=1
        return False
    stats["unverified"]+=1
    return True

@lru_cache(None)
def bounds(r,F):
    # All queried objects have <=23 distinct support points. The ambient
    # cap and the length exclusions are hereditary, permitting bisection.
    if r<=3:
        return tuple(max((s for (d0,s,z) in small[r,False] if d0==d and not z&mask(F)),
                         default=0 if d==0 else -1) for d in range(8))
    prev=bounds(r-1,F)
    out=[]
    for d in range(8):
        lo=-1; hi=min(24-d,1+out[-1] if out else 24)
        while hi-lo>1:
            s=(lo+hi)//2
            if d+s<=r+1 or lp(r,d,s,F,prev,False): lo=s
            else: hi=s
        out.append(lo)
    return tuple(out)

def closed(n,F):
    return tuple(sorted({j for j in range(3,n+1,3) if j in F or n-j in F}))
def inherited(l,n,F):
    return closed(l,tuple(j for j in range(3,l+1,3) if j in F or n-l+j in F))

@lru_cache(None)
def exclusions(r,d,s,F):
    n=2*d+s; out=[]
    for l in range(3,n//2+1,3):
        if l in F: continue
        f=inherited(l,n,F); g=inherited(n-l,n,F)
        for i in range(d+1):
            for j in range(d-i+1):
                k=l-i-2*j
                if not 0<=k<=s: continue
                if not possible(r,j,i+k,f) or not possible(r,d-i-j,s-k+i,g):
                    out.append((i,j,k))
    return tuple(out)

@lru_cache(None)
def possible(r,d,s,F):
    n=2*d+s
    assert n%3==0 and set(closed(n,F))==set(F)
    if n in F: return False
    if not n: return True
    # The nonzero multiplicities give an affine relation on ALL support
    # points. For >=4 points an otherwise free circuit realizes this
    # bound and has no proper augmented zero, except the half when s=0.
    if d+s<4 or (not s and d in F): return False
    r=min(r,d+s-2)
    if r<=3: return any(not z&mask(F) for z in smallidx[r,True,d,s])
    if r==d+s-2: return True
    if s>bounds(r,F)[d]: return False
    return lp(r,d,s,F,bounds(r-1,F),True,exclusions(r,d,s,F))

# Compute the root constraints with no assumption about the doubled core.
F=closed(30,(3,15))
extra=exclusions(7,7,16,F)
print("root forbidden lengths",F,"additional impossible (once,twice,singles) by size",
      {l:[p for p in extra if p[0]+2*p[1]+p[2]==l] for l in (6,9,12)},flush=True)
for l in (6,9,12):
    f=inherited(30-l,30,F)
    print("complement",30-l,"forbidden",f,"d:decision",
          [(d,possible(7,d,30-l-2*d,f)) for d in range(8) if 0<=30-l-2*d<=23-d],
          flush=True)

# Constrain every core relation orbit separately. The same W-subset
# hitting occupancy a hits all occupancies of a+K, K the affine core
# relations. If ANY member is forbidden, impose a zero coefficient.
# To keep full S7 histograms valid, add a profile only when EVERY
# permutation of its occupancy is killed (the next turn can retain labels).
from itertools import combinations
d=7
allv=np.indices((3,)*d,dtype=np.int8).reshape(d,-1).T
pows=3**np.arange(d-1,-1,-1)
hists=np.sort(np.stack([(allv==i).sum(1) for i in range(3)],axis=1),axis=1)
labels,hid=np.unique(hists,axis=0,return_inverse=True)
mono=next(i for i,p in enumerate(labels) if max(p)==7)
i1=(allv==1).sum(1); i2=(allv==2).sum(1)
bad=np.zeros((len(allv),17),bool)
for k in range(17):
    length=i1+2*i2+k
    bad[:,k]=np.isin(length,F)
    for i,j,t in extra:
        if k==t: bad[:,k]|=(i1==i)&(i2==j)
        if k==16-t: bad[:,k]|=(i1==i)&(i2==7-i-j)
seen={}; num=Counter()
def testcore(K):
    q=len(K); ranks=q
    col=np.all(allv@K.T%3==0,axis=1)
    co=np.bincount(hid[col],minlength=len(labels))*(3**(8-7+q))
    co[mono]-=3
    assert np.all(co%6==0)
    marg={tuple(map(int,p)):int(z//6) for p,z in zip(labels,co) if z}
    # Canonicalize the relation space under coordinate permutations before
    # doing the heavier coset calculation (cache via a complete labeled orbit).
    uv=np.array(list(__import__('itertools').product(range(3),repeat=q)),np.int8).reshape(3**q,q)
    rel=uv@K%3
    key=tuple(sorted(map(int,rel@pows)))
    if key in seen: return
    for prm in perms:
        seen[tuple(sorted(map(int,rel[:,prm]@pows)))]=1
    ids=(((allv[None,:,:]+rel[:,None,:])%3)@pows).min(0)
    taboo=np.zeros_like(bad)
    np.logical_or.at(taboo,ids,bad)
    kill=taboo[ids]; ex=set(extra)
    for i in range(8):
        for j in range(8-i):
            inds=(i1==i)&(i2==j)
            for k in np.flatnonzero(kill[inds].all(0)):
                if i+2*j+k<=15 and i+2*j+k not in F: ex.add((i,j,int(k)))
    ok=lp(7,7,16,F,bounds(6,F),True,ex,marg)
    num[q,"open" if ok else "excluded"]+=1
    print("core",q,K.tolist(),"additional forbidden profiles",len(ex),
          "open" if ok else "EXCLUDED",flush=True)

perms=list(permutations(range(7)))
testcore(np.empty((0,7),dtype=np.int8))
for q in range(1,4):
    uv=np.indices((3,)*q,dtype=np.int8).reshape(q,-1).T[1:]
    for piv in combinations(range(6),q):
        free=[(i,j) for i in range(q) for j in range(piv[i]+1,6) if j not in piv]
        grid=(np.indices((3,)*len(free),dtype=np.int8).reshape(len(free),-1).T
              if free else [()])
        for lo in range(0,len(grid),128):
            g=grid[lo:lo+128]; M=np.zeros((len(g),q,7),np.int8)
            for i,j in enumerate(piv): M[:,i,j]=1
            for t,(i,j) in enumerate(free): M[:,i,j]=g[:,t]
            M[:,:,-1]=-M[:,:,:-1].sum(2)%3
            for K in M[np.all(np.count_nonzero(uv@M%3,axis=2)>=4,axis=1)]: testcore(K)
print("exact orbit decisions",dict(num),"LP audit",dict(stats),
      "seconds",round(monotonic()-start,1),flush=True)
```
