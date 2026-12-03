```python
from math import comb
from functools import cache
from hashlib import sha256
from time import monotonic
import numpy as np

start = monotonic()
d = 15
pm = [(1 << j)-1 for j in range(16)]
layers = [(a,b) for a in range(7) for b in range(7-a)]
H = [32768,12952,6946,2942,940,212,30,12952,5119,2030,680,169,27,
     6946,2030,584,134,23,2942,680,134,20,940,169,23,212,27,30]

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
@cache
def L(n,k):
    return sum(C(n,i) for i in range(k+1))
def product(p,q):
    return [2*L(p+2*r,r)*L(q+14-2*r,7-r) for r in range(8)]
def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def rankcap(k,t):
    if t<=0: return C(d,k)
    if t>k: return 0
    return max(sum(C(t+2*r,i)*C(d-t-2*r,k-i)
                   for i in range(t+r,min(k,t+2*r)+1))
               for r in range((d-t)//2+1))

V=[]
for s in range(1<<d):
    k=s.bit_count()
    h=max(2*(s&m).bit_count()-j for j,m in enumerate(pm))
    for a,b in layers:
        if h>=max(2*a,2*(k+b)-d):
            V.append((a,s,b))
aa,ss,bb=np.array(V,dtype=np.int32).T
pc=np.array([i.bit_count() for i in range(1<<d)],dtype=np.int8)
kk=pc[ss]
fs=[]; gs=[]
for j,m in enumerate(pm):
    c=pc[ss&m]
    fs.append([pack(c-aa>=h) for h in range(23)])
    gs.append([pack(d-j-kk+c-bb>=h) for h in range(23)])
def row(u):
    a,s,b=u
    x=y=0
    for j,m in enumerate(pm):
        c=(s&m).bit_count()
        x |= fs[j][j-c+a]
        y |= gs[j][s.bit_count()-c+b]
    return x&y

masks=[pack((aa==a)&(bb==b)) for a,b in layers]
ranks=[pack(kk==k) for k in range(16)]
rc=[[rankcap(k,max(2*a,2*k-d+2*b)) for k in range(16)] for a,b in layers]
allv=(1<<len(V))-1
def coeffs(D):
    out=[]
    for i,mask in enumerate(masks):
        E=D&mask
        h=H[i]
        n=E.bit_count()
        if n>h//2 and n:
            n=sum(min(c,(E&r).bit_count()) for c,r in zip(rc[i],ranks) if c)
        out.append(min(h,n))
    return out

# Only these pairs were not cleared by the independent layer bounds.
P=[]; weights=[]; bench=[]
for q in range(2,154):
    for p in range(2,min(q,107)+1):
        w=[C(p,a)*C(q,b) for a,b in layers]
        B=max(product(p,q))
        if sum(x*h for x,h in zip(w,H))>B:
            P.append((p,q)); weights.append(w); bench.append(B)
assert len(P)==7448
assert max(map(sum,weights))*max(H)<2**63
W=np.array(weights,dtype=np.int64)
B=np.array(bench,dtype=np.int64)

# Every clique either has a first selected vertex in a tier, or avoids the
# entire tier. A branch is intersected with its witness's exact neighborhood.
# Order least permissive witnesses first; tie-break by raw generation index.
D=allv
branches=[]
for t in (6,5):
    idx=np.flatnonzero(aa+bb==t).tolist()
    ordered=sorted(idx,key=lambda i:((D&row(V[i])).bit_count(),i))
    for i in ordered:
        E=D&row(V[i])
        assert (E>>i)&1
        branches.append((i,coeffs(E)))
        D ^= 1<<i
    print("tier",t,"witnesses",len(idx),"remaining vertices",D.bit_count(),
          "elapsed",round(monotonic()-start,1),flush=True)
branches.append((-1,coeffs(D)))
def assess(branches):
    failures=np.zeros(len(P),dtype=np.int32)
    worst=np.zeros(len(P),dtype=np.int64)
    hard=[]
    for i,v in branches:
        U=W@np.array(v,dtype=np.int64)
        # A witness requiring a>p or b>q cannot be in the clique.
        if i!=-1:
            ix=layers.index((V[i][0],V[i][2]))
            U=np.where(W[:,ix]>0,U,0)
        fail=U>B
        failures+=fail
        worst=np.maximum(worst,U)
        if fail.any(): hard.append((int(fail.sum()),i))
    return failures,worst,sorted(hard,reverse=True)
def digest(it):
    h=sha256()
    for x in it: h.update((",".join(map(str,x))+"\n").encode())
    return h.hexdigest()
fails,worst,hard=assess(branches)
bad=[pair for pair,f in zip(P,fails) if f]
print("raw order: s, then (a,b) lexicographic; coefficient stream hash",
      digest((i,*v) for i,v in branches),"branches",len(branches))
print("unresolved pairs",len(bad),"unresolved pair-branches",int(fails.sum()),
      "never-failing branches",len(branches)-len(hard),"unresolved pair SHA",digest(bad))
print("worst branches (#pairs, type)",[(n,V[i] if i>=0 else "no degree >=5")
                                      for n,i in hard[:15]])
print("selected (p,q,B,coarse upper,unresolved branches)",
      [(p,q,int(B[i]),int(worst[i]),int(fails[i])) for i,(p,q) in enumerate(P)
       if (p,q) in {(2,2),(3,4),(2,20),(5,5),(10,10),(20,20),(30,40),(50,70),(90,100)}])
print("rows p:(first,last,count)",
      [(p,min(qs),max(qs),len(qs)) for p in range(2,108)
       if (qs:=[v for u,v in bad if u==p]) and (p<=12 or p%10==0 or p==bad[-1][0])],
      "elapsed",round(monotonic()-start,1))
```
