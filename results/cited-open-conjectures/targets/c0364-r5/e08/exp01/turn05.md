```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import gcd, lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

def lr(a,b,v,cap=4):
    if any(x>y for x,y in zip(a,v)) or sum(a)+sum(b)!=sum(v): return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx={z:k for k,z in enumerate(cells)}
    top=[idx.get((i-1,j),-1) for i,j in cells]
    right=[idx.get((i,j+1),-1) for i,j in cells]
    word=[0]*len(cells); used=[0]*len(b)
    def dfs(k,lim):
        if k==len(cells): return 1
        lo=word[top[k]]+1 if top[k]>=0 else 0
        hi=min(cells[k][0],len(b)-1,word[right[k]] if right[k]>=0 else len(b))
        ans=0
        for z in range(lo,hi+1):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]): continue
            used[z]+=1; word[k]=z; ans+=dfs(k+1,lim-ans); used[z]-=1
            if ans==lim: break
        return ans
    return dfs(0,cap)

def rev(x,n): return int(f"{x:0{n}b}"[::-1],2)
rows=[]
for r in range(1,8):
    items=[]; by=defaultdict(list)
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        z=(sum(1<<j for j in I),p); items.append(z); by[sum(p)].append(z)
    for pos,(i,a) in enumerate(items):
        for j,b in items[pos:]:
            for k,v in by[sum(a)+sum(b)]:
                if lr(a,b,v,2)==1:
                    rows.append((i,j,rev(k,8),r))
                    if i!=j: rows.append((j,i,rev(k,8),r))
H=np.array(sorted(rows),dtype=np.int16).T
assert H.shape==(4,8499)
bc=np.array([i.bit_count() for i in range(256)],dtype=np.int16)
C=np.array([8*bc[H[f]&((1<<j)-1)]-H[3]*j for f in range(3) for j in range(1,8)],dtype=np.int16)
def supp(t): return [7*f+j for f,m in enumerate(t) for j in range(7) if m>>j&1]
P=[tuple((m>>j).bit_count() for j in range(8)) for m in range(128)]
W=[sum(p) for p in P]
@lru_cache(None)
def four(t):
    j,i,k=sorted(t,key=lambda m:(W[m],m))
    q,rem=divmod(W[i]+W[j]+W[k],8)
    if rem: return False
    return lr(P[i],P[j],tuple(q-y for y in P[k][::-1]))==4
def subt(m):
    s=m
    while True:
        yield s
        if not s: break
        s=(s-1)&m

def reduce_rows(u):
    raw=np.unique(C[u].T,axis=0)
    if np.any(np.all(raw==0,axis=1)): return None
    d=len(u)
    lut=[{int(v):int.from_bytes(np.packbits(raw[:,j]<=v,bitorder="little").tobytes(),"little")
          for v in np.unique(raw[:,j])} for j in range(d)]
    allbits=(1<<len(raw))-1; keep=[]
    for i,row in enumerate(raw.tolist()):
        if min(row)>=0: continue
        dom=allbits^(1<<i)
        for j,v in enumerate(row):
            dom &= lut[j][v]
            if not dom: break
        if not dom: keep.append(i)
    D=np.vstack([np.eye(d,dtype=np.int16),raw[keep]])
    D=np.unique(D//np.gcd.reduce(np.abs(D),axis=1)[:,None],axis=0).astype(np.int32)
    n=len(D); active=np.ones(n,dtype=bool); seq=[]
    res=linprog(np.ones(d),A_ub=-D,b_ub=-np.ones(n),bounds=(None,None),method="highs")
    if not res.success: return None
    x=np.rint(1024*res.x).astype(np.int64)
    assert np.min(D@x)>0
    for i in np.argsort(-(D@x),kind="stable"):
        ids=np.flatnonzero(active & (np.arange(n)!=i))
        res=linprog(np.ones(len(ids)),A_eq=D[ids].T,b_eq=D[i],bounds=(0,None),method="highs")
        if not res.success: continue
        p=np.flatnonzero(res.x>1e-8)
        f=[Fraction(float(res.x[j])).limit_denominator(100000) for j in p]
        den=lcm(*(c.denominator for c in f)); num=[int(c*den) for c in f]
        if den>10**8 or not num or min(num)<=0: continue
        if any(sum(k*int(D[j,s]) for k,j in zip(num,ids[p]))!=den*int(D[i,s]) for s in range(d)):
            continue
        seq.append((int(i),den,tuple(zip(map(int,ids[p]),num)))); active[i]=False
    return D[active],sha256(repr(seq).encode()).hexdigest()[:16]

def test(t):
    u=supp(t); d=len(u)
    red=reduce_rows(u)
    if red is None: return
    A,fh=red
    w=np.array([1+k%7 for k in u],dtype=np.int32)
    j=next(j for j in range(d) if w[j]%2)
    B=np.eye(d,dtype=np.int32)
    B[j]=(-pow(int(w[j]),-1,8)*w)%8; B[j,j]=8
    assert np.all((w@B)%8==0)
    step=np.gcd.reduce(np.abs(A@B),axis=1)
    # h ranges over all binary-gap subboundaries with at least four tableaux.
    # An obstruction (row i, level k) means b_i/step_i <= k.
    # For every generator b not covered by h at least one must hold.
    good=[]
    for a in subt(t[0]):
        for b in subt(t[1]):
            for c in subt(t[2]):
                if four(tuple(sorted((a,b,c)))):
                    h=a|(b<<7)|(c<<14)
                    good.append((h,(a,b,c)))
    if not good:
        print(t,"no binary witnesses",flush=True); return
    xs=np.array([[(h>>k)&1 for k in u] for h,_ in good],dtype=np.int16)
    V=xs@A.T
    assert V.min()>=0 and np.all(V%step==0)
    V=V//step
    scores=np.count_nonzero(V>1,axis=1); order=np.argsort(scores,kind="stable")
    best=int(order[0]); nzero=int(np.sum(scores==0))
    print("orbit",t,"rows",len(A),"Farkas hash",fh,"four-witnesses",len(good),
          "universal",nzero,"best",good[best][1],"obstruction count",int(scores[best]),
          "minimum counts",sorted(Counter(map(int,scores)).items())[:5],flush=True)
    if nzero: return
    # Try a small, exact disjunctive covering certificate. At a node,
    # one must evade the best remaining h. If the upper-bound branch is
    # impossible, accept that leaf only with an exact Farkas identity.
    # In normalized dual-facet units a strict integral point has Ax >= step.
    upper={}; stats=Counter(); digest=sha256(); begun=monotonic()
    def exact_infeasible():
        ids=list(upper); DD=np.vstack((A,-A[ids]))
        rhs=np.r_[step,[-int(step[i])*upper[i] for i in ids]]
        z=linprog(np.zeros(d),A_ub=-DD,b_ub=-rhs,bounds=(None,None),method="highs")
        if z.success: return z.x
        if z.status!=2: return False
        dual=linprog(np.ones(len(DD)),A_eq=np.vstack((DD.T,rhs)),
                     b_eq=[0]*d+[1],bounds=(0,None),method="highs")
        if not dual.success: return False
        nz=np.flatnonzero(dual.x>1e-8)
        f=[Fraction(float(dual.x[i])).limit_denominator(1000000) for i in nz]
        den=lcm(*(c.denominator for c in f)); nums=[int(c*den) for c in f]
        if min(nums)<=0 or any(sum(k*int(DD[j,s]) for k,j in zip(nums,nz))!=0 for s in range(d)):
            return False
        if sum(k*int(rhs[j]) for k,j in zip(nums,nz))<=0: return False
        digest.update(repr((tuple(upper.items()),tuple(zip(map(int,nz),nums)))).encode())
        stats["exact_leaves"]+=1
        return None
    def branch():
        stats["nodes"]+=1
        if stats["nodes"]>150 or monotonic()-begun>9: return False
        x=exact_infeasible()
        if x is None: return True
        if x is False: return False
        # Branch on a witness covering the feasible LP anchor, postponing
        # witnesses already certainly escaped by one of the current bounds.
        ids=list(upper)
        poss=np.flatnonzero(np.all(V[:,ids]<=np.array([upper[i] for i in ids]),axis=1)) if ids else np.arange(len(V))
        anchor=(A@x)/step
        cover=poss[np.all(V[poss]<=anchor+1e-7,axis=1)]
        choices=cover if len(cover) else poss
        if not len(choices): stats["uncovered_relaxation"]+=1; return False
        k=int(choices[np.argmin(scores[choices])])
        for i in np.flatnonzero(V[k]>1):
            i=int(i); val=int(V[k,i])-1
            old=upper.get(i)
            assert old is None or old>val
            upper[i]=val
            ok=branch()
            if old is None: del upper[i]
            else: upper[i]=old
            if not ok: return False
        return True
    result=branch()
    print("  all strict lattice boundaries covered?",result,dict(stats),
          "tree fingerprint",digest.hexdigest()[:16],flush=True)

t0=monotonic()
for t in [(23,83,105),(14,31,122),(8,127,127),(5,63,127),(30,61,103),
          (27,55,109),(47,51,116),(55,91,105)]:
    def loss(m):
        cuts=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
        return sum((y-x)*(y-x-1)//2 for x,y in zip(cuts,cuts[1:]))
    if sum(map(loss,t))==12 and 12<=len(supp(t))<=17: test(t)
print("elapsed",round(monotonic()-t0,2),flush=True)
```
