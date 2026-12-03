```python
from itertools import product
from math import comb, prod
from collections import defaultdict
from time import monotonic
import numpy as np

def katona(d):
    e = d - d % 2
    return (1 << (d-e)) * sum(comb(e,k) for k in range(e//2+1,e+1))

scores = {d:katona(d)*katona(30-d) for d in range(2,29)}
M = max(scores.values())
print("global product:", M, "splits:", [d for d in scores if scores[d]==M], flush=True)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def transpose(rows, n):
    k = (n+7)//8
    a = np.frombuffer(b''.join(r.to_bytes(k,'little') for r in rows),
                      dtype=np.uint8).reshape(n,k)
    t = np.packbits(np.unpackbits(a,axis=1,bitorder='little')[:,:n].T,
                    axis=1,bitorder='little')
    return [int.from_bytes(r.tobytes(),'little') for r in t]

def graph(d):
    d = tuple(d)
    ws = []
    for u in product(*(range(x+1) for x in d)):
        if sum(max(0,2*z-x) for z,x in zip(u,d)) < 2: continue
        if sum(max(0,x-2*z) for z,x in zip(u,d)) < 2: continue
        ws.append((prod(comb(x,z) for x,z in zip(d,u)),u))
    ws.sort(reverse=True)
    W = [w for w,u in ws]
    U = [u for w,u in ws]
    n = len(U)
    ix = {u:i for i,u in enumerate(U)}
    full = (1<<n)-1

    # Whole equal-size blocks may be interchanged. Compress a single retained
    # orientation toward earlier/larger count. Within that orientation both
    # minima dominate the cross-orientation minima (convex rearrangement).
    # Iterate to stability; all forward swaps of any selected profile are forced.
    pred = [[] for _ in U]
    for i,u in enumerate(U):
        for h in range(5):
            for j in range(h+1,5):
                if d[h]==d[j] and u[h]<u[j]:
                    v=list(u); v[h],v[j]=v[j],v[h]
                    pred[i].append(ix[tuple(v)])
    order=sorted(range(n),key=U.__getitem__,reverse=True)
    def propagate(rows):
        out = rows.copy()
        for i in order:
            for j in pred[i]: out[i] |= out[j]
        return out
    D=propagate([1<<i for i in range(n)])
    A=transpose(D,n)

    le=[]; ge=[]
    for j,x in enumerate(d):
        eq=[0]*(x+1)
        for i,u in enumerate(U): eq[u[j]] |= 1<<i
        lo=[0]+eq.copy()+[0]
        hi=[0]+eq.copy()+[0]
        for k in range(1,len(lo)): lo[k] |= lo[k-1]
        for k in range(len(hi)-2,-1,-1): hi[k] |= hi[k+1]
        le.append(lo); ge.append(hi)
    C=[]
    for u in U:
        i0=i1=z0=z1=full
        for j,(x,c) in enumerate(zip(d,u)):
            t=x-c+1
            i1=(i1 & le[j][t]) | (i0 & le[j][t+1])
            i0 &= le[j][t]
            z1=(z1 & ge[j][t]) | (z0 & ge[j][t-1])
            z0 &= ge[j][t]
        C.append(i1|z1)
    C=propagate(transpose(propagate(C),n))
    live=sum(1<<i for i in range(n) if not (C[i]>>i)&1)
    planes=[sum(1<<i for i,w in enumerate(W) if w>>k&1)
            for k in range(max(W).bit_length())]
    def weight(s):
        return sum(((s&p).bit_count()<<k) for k,p in enumerate(planes))
    return U,W,D,A,C,live,weight

def cover(s,W,C,stop=None):
    # Integer multiplicities on cliques of conflicting profiles. A unit of
    # multiplicity can pay for at most one selected profile in that clique.
    rem=W.copy()
    price=0
    while s:
        v=s
        group=[]
        while v:
            b=v&-v; i=b.bit_length()-1
            group.append(i)
            v &= C[i] & ~b
        delta=min(rem[i] for i in group)
        price+=delta
        if stop is not None and price>stop: return None
        for i in group:
            rem[i]-=delta
            if rem[i]==0: s ^= 1<<i
    return price

def search(g,seconds):
    U,W,D,A,C,live,weight=g
    end=monotonic()+seconds
    stack=[(live,0,0)]
    nodes=pruned=0
    while stack and monotonic()<end:
        s,f,chosen=stack.pop()
        nodes+=1
        if f>M:
            us=[U[i] for i in bits(chosen)]
            return "WIN",f,us
        if f+weight(s)<=M or cover(s,W,C,M-f) is not None:
            pruned+=1
            continue
        # Branch using both consequences of an inclusion and all profiles
        # forbidden by an exclusion. The two children exhaust this node.
        def score(i):
            loss=weight(C[i]&s)
            excluded=weight(A[i]&s)
            return (min(loss,excluded),loss*excluded)
        i=max((j for _,j in zip(range(32),bits(s))),key=score)
        b=1<<i
        take=D[i]&s
        stack.append((s&~A[i],f,chosen))
        stack.append((s&~(C[i]|take),f+weight(take),chosen|take))
    return ("CERTIFIED" if not stack else "unfinished"),nodes,pruned,len(stack)

classes=defaultdict(list)
for a in range(1,14):
    for b in range(17,30):
        classes[tuple(sorted((a,14-a,2,b-16,30-b)))].append((a,b))
start=tuple(sorted((12,2,2,2,12)))
print("partitions",sum(map(len,classes.values())),"isomorphism classes",len(classes),flush=True)

def run_class(d,seconds):
    t=monotonic()
    g=graph(d)
    U,W,D,A,C,s,weight=g
    # Find a symmetry-compressed benchmark product using entire blocks.
    ok=False
    for side in range(1,31):
        X=[j for j in range(5) if side>>j&1]
        m=sum(d[j] for j in X)
        if m not in (14,16): continue
        P=sum(1<<i for i,u in enumerate(U)
              if sum(u[j] for j in X)>=m//2+1 and
                 sum(u[j] for j in range(5) if j not in X)<=(30-m)//2-1)
        if P&~s or any(C[i]&P for i in bits(P)): continue
        assert weight(P)==M
        ok=True; break
    assert ok
    bound=cover(s,W,C)
    print("blocks",d,"rep",(12,18) if d==start else classes[d][0],
          "multiplicity",len(classes[d]),"self-ok",len(U),"compressed",s.bit_count(),
          "root UB",bound,"setup sec",round(monotonic()-t,2),flush=True)
    result=("CERTIFIED",1,1,0) if bound<=M else search(g,seconds)
    print("result",d,result,flush=True)
    if result[0]=="WIN":
        us=result[2]
        vals=[(sum(max(0,x+y-z) for x,y,z in zip(u,v,d)),
               sum(max(0,z-x-y) for x,y,z in zip(u,v,d)))
              for i,u in enumerate(us) for v in us[i:]]
        assert min(x for x,y in vals)>=2 and min(y for x,y in vals)>=2
        assert sum(prod(comb(z,x) for x,z in zip(u,d)) for u in us)==result[1]
        print("verified minima",min(x for x,y in vals),min(y for x,y in vals),flush=True)
    return result

for d in [start,(1,1,2,13,13),(2,7,7,7,7),(1,2,2,12,13)]:
    if run_class(d,35)[0]=="WIN": break
```
