```python
from itertools import product
from math import comb
from collections import defaultdict
import numpy as np

P = 1054698583487138
T = np.array([sum(comb(24,j) for j in range(k,25)) for k in range(25)] + [0], dtype=np.int64)

# Order the middle coordinates as 29,30,61,31,32. The two adjacent
# four-point blocks are [25,28] and [33,36]. On their counts l,r and the
# five-bit middle trace c, impose x >= 18-f(c)-g(l,r), where x counts
# left outer ones. Impose its reversed complement for right outer zeros.
# Enumerate ALL integral complement-antisymmetric, monotone, edge-rise
# 0/1 tables f and g, not just linear tables or changes in one trace.
def tables(nodes, cap):
    ix = {v:i for i,v in enumerate(nodes)}
    opp = [ix[tuple(m-z for m,z in zip(cap,v))] for v in nodes]
    revcomp = [ix[tuple(m-z for m,z in zip(cap,v[::-1]))] for v in nodes]
    edges = [[] for _ in nodes]
    for i,v in enumerate(nodes):
        for k,m in enumerate(cap):
            if v[k] < m:
                w = list(v)
                w[k] += 1
                j = ix[tuple(w)]
                edges[i].append((j,-1,0))
                edges[j].append((i,0,1))
    R = sum(cap)//2
    reps = [i for i in sorted(range(len(nodes)),key=lambda i:(sum(nodes[i]),nodes[i]))
            if (sum(nodes[i]),nodes[i]) <= (sum(nodes[opp[i]]),nodes[opp[i]])]
    a = [None]*len(nodes)
    def visit(k):
        if k == len(reps):
            yield tuple(a)
            return
        i = reps[k]
        j = opp[i]
        lo,hi = -R,R
        for u,lb,ub in edges[i]:
            if a[u] is not None:
                lo,hi = max(lo,a[u]+lb),min(hi,a[u]+ub)
        if i==j:
            lo,hi=max(lo,0),min(hi,0)
        for z in range(lo,hi+1):
            a[i],a[j] = z,-z
            if all(a[u] is None or lb<=a[h]-a[u]<=ub
                   for h in (i,j) for u,lb,ub in edges[h]):
                yield from visit(k+1)
            a[i]=a[j]=None
    affine = {tuple(sum(e*z for e,z in zip(s,v))-sum(e*m for e,m in zip(s,cap))//2
                    for v in nodes)
              for s in product((0,1),repeat=len(cap)) if sum(e*m for e,m in zip(s,cap))%2==0}
    weights = [np.prod([comb(m,z) for m,z in zip(cap,v)],dtype=np.int64).item() for v in nodes]
    groups = {}
    for a0 in visit(0):
        hist = [0]*((2*R+1)**2)
        for i,j in enumerate(revcomp):
            hist[(a0[i]+R)*(2*R+1)+a0[j]+R] += weights[i]
        key=(a0 in affine,tuple(hist))
        if key in groups:
            groups[key][0]+=1
        else:
            groups[key]=[1,a0]
    keys=list(groups)
    return (np.array([k[1] for k in keys],dtype=np.int64),
            np.array([k[0] for k in keys],bool),
            np.array([groups[k][0] for k in keys],dtype=np.int64),
            [groups[k][1] for k in keys])

C=list(product(range(2),repeat=5))
G=list(product(range(5),repeat=2))
F,fa,fc,fr=tables(C,(1,1,1,1,1))
B,ba,bc,br=tables(G,(4,4))
i,j=np.indices((5,5)).reshape(2,-1)-2
l,r=np.indices((9,9)).reshape(2,-1)-4
K=T[18-i[:,None]-l]*T[18-j[:,None]-r]
scores=F @ (K @ B.T)
print("actual tables f,g; distinct scored classes f,g; table pairs:",
      int(fc.sum()),int(bc.sum()),len(F),len(B),int(fc.sum())*int(bc.sum()),flush=True)
sizes=np.unique(scores)
print("five largest distinct full sizes:",sizes[-5:].tolist(),flush=True)
print("strictly improving table pairs:",
      sum(int(fc[h])*int(bc[k]) for h,k in zip(*np.where(scores>P))),flush=True)

# Independently verify the best member in each stratum using the ordered
# pair tests on H. Every fiber is a rectangle with x,y>=12, so the two
# lower endpoints give the exact minima, even for an orbit paired with itself.
h=np.array((4,1,1,1,1,4),dtype=np.int16)
V=np.array(list(product(*(range(int(z)+1) for z in h))),dtype=np.int16)
s=V[:,None,:]+V[None,:,:]-h
I=np.maximum(s,0).sum(2)
O=np.maximum(-s,0).sum(2)
D=np.maximum(V[:,None,:]-V[None,:,::-1],0).sum(2)
w=np.array([comb(4,int(a[0]))*comb(4,int(a[-1])) for a in V],dtype=np.int64)
X=21-V[:,:3].sum(1)
Y=21-(h[3:]-V[:,3:]).sum(1)
base=int((w*T[X]*T[Y]).sum())
assert 2*base==P
ci={c:k for k,c in enumerate(C)}
gi={g:k for k,g in enumerate(G)}
def verify(fi,bi):
    f,b=fr[fi],br[bi]
    def bound(a,bit):
        l,e1,e2,e3,e4,r=map(int,a)
        return 18-f[ci[e1,e2,bit,e3,e4]]-b[gi[l,r]]
    x=np.array([bound(a,0) for a in V])
    y=np.array([bound(h-a[::-1],1) for a in V])
    assert min(x.min(),y.min())>=12
    mm=(int((x[:,None]+x[None,:]-24+I).min()),
        int((y[:,None]+y[None,:]-24+O).min()),
        int((x[:,None]+y[None,:]-24+D).min()))
    H=int((w*T[x]*T[y]).sum())
    assert mm[0]>=12 and mm[1]>=11 and mm[2]>=12 and 2*H==scores[fi,bi]
    overlap=int((w*T[np.maximum(x,X)]*T[np.maximum(y,Y)]).sum())
    S=(x<X)|(y<Y)
    k=X.copy(); u=Y.copy()
    if S.any():
        k=np.maximum.reduce((k,(36-x[S,None]-I[S]).max(0),(36-y[S,None]-D[:,S].T).max(0)))
        u=np.maximum.reduce((u,(35-y[S,None]-O[S]).max(0),(36-x[S,None]-D[S]).max(0)))
    kept=int((w*T[np.minimum(k,25)]*T[np.minimum(u,25)]).sum())
    return mm,H-overlap,base-kept
for af,ab in product((True,False),repeat=2):
    mask=(fa==af)[:,None] & (ba==ab)
    peak=int(scores[mask].max())
    rr,ss=np.where(mask & (scores==peak))
    count=sum(int(fc[h])*int(bc[k]) for h,k in zip(rr,ss))
    rr0,ss0=int(rr[0]),int(ss[0])
    cert=verify(rr0,ss0)
    print("affine(f,g)",(af,ab),"maximum, ties, deficit",peak,count,P-peak,
          "H minima(I,O,directed D); actual added and union deleted",cert,flush=True)
    if peak>P or cert[1]>cert[2]:
        print("WITNESS f and g in lexicographic coordinate order",fr[rr0],br[ss0],flush=True)
```
