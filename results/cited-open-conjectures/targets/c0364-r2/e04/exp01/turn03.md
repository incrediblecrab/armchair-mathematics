```python
import itertools
from collections import Counter
import numpy as np

def hive(n):
    V = [(i,j) for i in range(n+1) for j in range(n+1-i)]
    I = [p for p in V if min(p)>0 and sum(p)<n]
    ix = {p:k for k,p in enumerate(V)}
    D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    E, B, H = {}, [], []
    for p in V:
        for t,(a,b) in enumerate(D[:3]):
            q = p[0]+a,p[1]+b
            x,y = [(p[0]+D[j%6][0],p[1]+D[j%6][1]) for j in (t-1,t+1)]
            if not all(z in ix for z in (q,x,y)): continue
            E[frozenset((p,q))] = len(B)
            row = [0]*len(V)
            for z,c in [(p,1),(q,1),(x,-1),(y,-1)]: row[ix[z]]=c
            B.append(row)
    B = np.array(B,dtype=np.int64)
    A = B[:,[ix[p] for p in I]]
    for p in I:
        e = [E[frozenset((p,(p[0]+a,p[1]+b)))] for a,b in D]
        h = [(e[0],e[3]),(e[2],e[5]),(e[4],e[1])]
        assert all(np.array_equal(B[a]-B[b],B[h[0][0]]-B[h[0][1]]) for a,b in h)
        H.append(h)
    return A,H

def primitive(M):
    M = M[np.any(M!=0,axis=1)]
    M = M//np.gcd.reduce(abs(M),axis=1)[:,None]
    return np.unique(M*np.sign(M[np.arange(len(M)),np.argmax(M!=0,axis=1)])[:,None],axis=0)

def wedge_plan(d,k):
    prev = {t:i for i,t in enumerate(itertools.combinations(range(d),k-1))}
    cur = list(itertools.combinations(range(d),k))
    return [(np.array([prev[t[:j]+t[j+1:]] for t in cur]),
             np.array([t[j] for t in cur]),(-1)**(k-1-j)) for j in range(k)]

def fan(A):
    d = A.shape[1]
    N = W = primitive(A)
    for k in range(2,d):
        plan = wedge_plan(d,k)
        def wed(v):
            return sum(s*W[:,ii]*v[jj] for ii,jj,s in plan)
        if k==d-1:
            planes = np.unique(np.array([np.any(wed(v)!=0,axis=1) for v in A]).T,axis=0)
        W = primitive(np.vstack([wed(v) for v in N]))
    R = W[:,::-1]*np.array([(-1)**j for j in range(d)])
    return np.vstack((R,-R)),planes

def packed(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def in_span(r,vec):
    # Called only with zero, one or two vectors; use unbounded integers.
    basis = []
    for v in vec:
        w = v.astype(object)
        for p,b in basis: w = w*b[p]-b*w[p]
        ix = np.flatnonzero(w)
        if len(ix): basis.append((ix[0],w))
    w = r.astype(object)
    for p,b in basis: w = w*b[p]-b*w[p]
    return not np.any(w)

def splits(l,h,cap):
    dif = [l[a]-l[b] for a,b in h]
    if min(dif)==max(dif): return ()
    out = set()
    for delta in range(min(dif),max(dif)+1):
        m = list(l)
        for a,b in h:
            m[a]=min(cap,max(l[a],l[b]+delta))
            m[b]=min(cap,max(l[b],l[a]-delta))
        m=tuple(m)
        if m==l: return ()
        out.add(m)
    return tuple(sorted(out))

A,H = hive(5)
R,P = fan(A)
U = sorted((set(itertools.product(range(-2,3), repeat=A.shape[1])) |
            set(map(tuple,R))) - {(0,)*A.shape[1]})
U = np.array(U,dtype=np.int64)
T = -A@U.T
cap = int(T.max())
ok = [[packed(row<=v) for v in range(cap+1)] for row in T]
full = (1<<len(U))-1
print("rank=5, coordinates,rhombi,rays,planes,moves,cap:",
      A.shape[1],len(A),len(R),len(P),len(U),cap,flush=True)

def classify(l,r):
    bits = full
    for j,k in enumerate(l): bits &= ok[j][k]
    if bits.bit_count()>=3: return "four"
    vs = []
    while bits:
        b=bits&-bits
        vs.append(U[b.bit_length()-1])
        bits ^= b
    if r is not None and in_span(r,vs): return "spanned"
    return "open"

stats,root,examples = Counter(),Counter(),[]
for kind,objects in (("ray",R),("plane",P)):
    for i,obj in enumerate(objects):
        r = obj if kind=="ray" else None
        l = tuple(map(int,A@obj<0 if r is not None else obj))
        root[kind,classify(l,r)] += 1
        stack,seen = [l],set()
        while stack:
            l = stack.pop()
            if l in seen: continue
            seen.add(l)
            verdict = classify(l,r)
            if verdict!="open":
                stats[kind,verdict]+=1
                continue
            choices = [q for h in H if (q:=splits(l,h,cap))]
            if not choices:
                stats[kind,"unresolved"]+=1
                if len(examples)<5: examples.append((kind,i,obj.tolist(),l))
                continue
            q=min(choices,key=lambda q:(len(q),-min(sum(m) for m in q)))
            stats[kind,"split"]+=1
            stack.extend(q)
    print(kind,"finished",flush=True)
print("root verdicts:",dict(root))
print("propagated verdicts:",dict(stats))
print("first unresolved leaves:",examples)
```
