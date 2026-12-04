```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from fractions import Fraction
from math import lcm, gcd
from hashlib import sha256
from time import monotonic
import json
import numpy as np
from scipy.optimize import linprog

work=Path("/tmp/ktt_s9_p37e_9so")
if (work/"setup9.py").is_file():
    exec((work/"setup9.py").read_text())
else:
    work=Path(mkdtemp(prefix="ktt_s9_"))
    # Rebuild the same ordered Horn matrix if the preceding filesystem was reset.
    def lr(a,b,v,cap=4):
        if sum(a)+sum(b)!=sum(v) or any(x>y for x,y in zip(a,v)): return 0
        cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
        index={z:k for k,z in enumerate(cells)}
        top=[index.get((i-1,j),-1) for i,j in cells]
        right=[index.get((i,j+1),-1) for i,j in cells]
        w=[0]*len(cells); used=[0]*len(b)
        def dfs(k,lim):
            if k==len(cells): return 1
            lo=w[top[k]]+1 if top[k]>=0 else 0
            hi=min(cells[k][0],len(b)-1,w[right[k]] if right[k]>=0 else len(b))
            s=0
            for z in range(lo,hi+1):
                if used[z]>=b[z] or (z and used[z]>=used[z-1]): continue
                used[z]+=1; w[k]=z; s+=dfs(k+1,lim-s); used[z]-=1
                if s==lim: break
            return s
        return dfs(0,cap)
    rev=lambda m,n:int(f"{m:0{n}b}"[::-1],2)
    rows=[]
    for r in range(1,8):
        items=[]; by=defaultdict(list)
        for I in combinations(range(8),r):
            p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
            it=(sum(1<<j for j in I),p); items.append(it); by[sum(p)].append(it)
        for pos,(i,a) in enumerate(items):
            for j,b in items[pos:]:
                for k,v in by[sum(a)+sum(b)]:
                    if lr(a,b,v,2)==1:
                        rows.append((i,j,rev(k,8),r))
                        if i!=j: rows.append((j,i,rev(k,8),r))
    H=np.array(sorted(rows),dtype=np.int16).T
    assert H.shape==(4,8499)
    bits=np.array([i.bit_count() for i in range(256)],dtype=np.int16)
    C=np.array([8*bits[H[f]&((1<<j)-1)]-H[3]*j for f in range(3) for j in range(1,8)],dtype=np.int16)
    def loss(m):
        cuts=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
        return sum((y-x)*(y-x-1)//2 for x,y in zip(cuts,cuts[1:]))
    L=list(map(loss,range(128))); R=[rev(m,7) for m in range(128)]
    reps=[t for t in combinations_with_replacement(range(128),3) if sum(L[m] for m in t)==12
          and 12<=sum(m.bit_count() for m in t)<=17 and t<=tuple(sorted(R[m] for m in t))]
    def support(t): return tuple(7*f+j for f,m in enumerate(t) for j in range(7) if m>>j&1)
    def parts(u,x):
        d=[[0]*7 for _ in range(3)]
        for k,y in zip(u,x): d[k//7][k%7]=int(y)
        p=[tuple(sum(a[j:]) for j in range(8)) for a in d]; choices=[]
        for z in (p,[tuple(a[0]-b for b in a[::-1]) for a in p]):
            q,r=divmod(sum(map(sum,z)),8); assert not r
            for j in range(3):
                i,k=[n for n in range(3) if n!=j]
                choices.append((sum(z[j]),z[i],z[j],tuple(q-y for y in z[k][::-1])))
        return min(choices)[1:]

print("workspace",work,"stored reduced cones",len(list(work.glob("cone_*.npz"))),flush=True)
start=monotonic()

# On the trace lattice, the primitive height of a row a is gcd(a.L).
# Produce an explicit lattice basis using one odd column height as pivot.
# A common dominated boundary, if found, covers every degree-one generator
# in that orbit, without assuming that the all-ones boundary dominates it.
for path in sorted(work.glob("cone_*.npz")):
    t=tuple(map(int,path.stem.split("_")[1:])); u=support(t); n=len(u)
    A=np.load(path)["A"].astype(np.int32)
    w=np.array([1+k%7 for k in u],dtype=np.int32)
    pivot=next(j for j in range(n) if w[j]%2)
    B=np.eye(n,dtype=np.int32)
    B[pivot]=(-pow(int(w[pivot]),-1,8)*w)%8
    B[pivot,pivot]=8
    assert np.all((w@B)%8==0)
    h=np.gcd.reduce(np.abs(A@B),axis=1)
    hist=Counter(); best=None; best_wit=None
    for lo in range(0,1<<n,1024):
        X=((np.arange(lo,min(lo+1024,1<<n))[:,None]>>np.arange(n))&1).astype(np.int32)
        X=X[((X@w)%8)==0]; V=X@A.T
        ok=np.all(V>=0,axis=1)
        nums=np.count_nonzero(V>h,axis=1)
        for j in np.argsort(nums):
            if not ok[j] or (best is not None and nums[j]>best): continue
            x=X[j]; a,b,v=parts(u,x)
            if lr(a,b,v)<4: continue
            m=int(nums[j]); hist[m]+=1
            if best is None or m<best: best=m; best_wit=tuple(map(int,x))
    print("orbit",t,"minimum number of facet obstructions for a binary four-witness",best,
          "gap vector",best_wit,flush=True)

# Exact strict-feasibility census. Dual certificates use Horn row indices
# 0..8498, followed by coordinate inequalities indexed 8499..8499+d-1.
def classify(t):
    u=support(t); d=len(u)
    A=np.ascontiguousarray(C[list(u)].T)
    w=np.array([1+k%7 for k in u],dtype=np.int64)
    x=np.ones(d,dtype=np.int64)
    selected=[]
    for _ in range(100):
        slack=A@x
        if slack.min()>0:
            x*=8//gcd(8,int(w@x))
            assert min(x)>0 and min(A@x)>0 and (w@x)%8==0
            return "strict",x.tolist()
        broken=np.flatnonzero(slack<=0)
        chosen=sorted(broken,key=lambda i:(int(slack[i]),int(i)))[:12]
        selected=list(dict.fromkeys(selected+list(map(int,chosen))))
        D=np.vstack([A[selected],np.eye(d,dtype=np.int16)])
        res=linprog(np.ones(d),A_ub=-D,b_ub=-np.ones(len(D)),bounds=(None,None),method="highs")
        if res.success:
            for scale in (1,8,64,1024,65536):
                y=np.rint(scale*res.x).astype(np.int64)
                if (D@y).min()>0:
                    x=y
                    break
            else: raise ArithmeticError("strict rounding")
            continue
        assert res.status==2
        eq=np.vstack([D.T,np.ones(len(D))])
        z=linprog(np.zeros(len(D)),A_eq=eq,b_eq=[0]*d+[1],bounds=(0,None),method="highs")
        assert z.success
        ids=np.flatnonzero(z.x>1e-8)
        f=[Fraction(float(z.x[j])).limit_denominator(1000000) for j in ids]
        den=lcm(*(x.denominator for x in f)); c=[int(x*den) for x in f]
        assert min(c)>0 and all(sum(k*int(D[j,i]) for k,j in zip(c,ids))==0 for i in range(d))
        labels=selected+list(range(8499,8499+d))
        return "empty",[[labels[j],k] for j,k in zip(ids,c)]
    raise ArithmeticError(("row generation",t))

stats=Counter(); ordered=Counter(); certs=[]; first_empty=None
from itertools import permutations
for idx,t in enumerate(reps):
    typ,cert=classify(t)
    certs.append((t,typ,cert))
    d=len(support(t)); stats[d,typ]+=1
    ordered[d,typ]+=len(set(permutations(t))|set(permutations(tuple(R[m] for m in t))))
    if typ=="empty" and first_empty is None: first_empty=(t,cert)
    if idx%256==255 and monotonic()-start>244: break
payload=json.dumps(certs,separators=(",",":")).encode()
(work/"strict9.json").write_bytes(payload)
np.savez_compressed(work/"setup9_arrays.npz",C=C,H=H,reps=np.asarray(reps),R=np.asarray(R))
print("patterns classified",len(certs),"of",len(reps),"orbit counts",sorted(stats.items()),
      "ordered counts",sorted(ordered.items()),"first empty certificate",first_empty,
      "certificate SHA256",sha256(payload).hexdigest(),"seconds",round(monotonic()-start,1),flush=True)
```
