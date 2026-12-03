```python
from math import comb
from time import monotonic
from collections import Counter
import numpy as np

def benchmark(n, p, q):
    def f(m, t):
        a = m - (m-t) % 2
        return sum(comb(a, i) for i in range((a+t)//2, a+1)) << (m-a)
    v = [f(m,p)*f(n-m,q) for m in range(p,n-q+1)]
    return max(v), [p+i for i,z in enumerate(v) if z == max(v)]

def pack(v):
    return int.from_bytes(np.packbits(v, bitorder='little').tobytes(), 'little')

def prepare(n):
    x = np.arange(1 << n, dtype=np.int32)
    k = np.fromiter((i.bit_count() for i in range(len(x))), np.int16)
    P = np.column_stack([k[x & ((1 << d)-1)] for d in range(n+1)])
    Q = np.column_stack([d-k[x >> (n-d)] for d in range(n+1)])
    return x,k,P,Q

def shores(n, vals, T, t):
    # E(a) consists of all variables whose prefix counts are <= those of a.
    # After [t-1], the caps a,b partition the coordinates. Thus E(a) x E(b)
    # is all conflicts. Every failing pair is in one such rectangle: replace
    # the first t-1 ones of its first member by [t-1] to get the cap a.
    lo, high = (1 << (t-1))-1, (1 << n)-1
    caps = set()
    for v in vals:
        a = int(v)
        for _ in range(t-1):
            a &= a-1
        a |= lo
        b = (high ^ a) | lo
        caps.add((min(a,b), max(a,b)))
    full = (1 << len(vals))-1
    le = [[pack(T[:,d] <= j) for j in range(d+1)] for d in range(n+1)]
    def shore(a):
        s, j = full, 0
        for d in range(1,n+1):
            j += (a >> (d-1)) & 1
            if d == n or (a >> d) & 1:
                s &= le[d][j]
        return s
    ans = []
    for a,b in sorted(caps):
        l,r = shore(a),shore(b)
        if l and r:
            assert not l&r
            ans.append((l,r))
    return ans

def revcomp(v,n):
    return int(format(((1<<n)-1)^int(v), '0%db'%n)[::-1],2)

def build(n,p,q,V,P,Q):
    raw = shores(n,V,P[V],p) + shores(n,[revcomp(v,n) for v in V],Q[V],q)
    # Identical shores can be paired with the union of their opposite shores.
    byshore = {}
    for a,b in raw:
        byshore[a] = byshore.get(a,0) | b
        byshore[b] = byshore.get(b,0) | a
    return sorted({(min(a,b),max(a,b)) for a,b in byshore.items()},
                  key=lambda z: (-min(z[0].bit_count(),z[1].bit_count()),
                                 -(z[0].bit_count()+z[1].bit_count()),z))

def cert(n,p,q,M,V,U,P,k):
    F = {int(v) for i,v in enumerate(V) if U>>i & 1}
    def left(a):
        for d in range(n-1):
            if (a>>d)&3 == 2:
                yield a^(3<<d)
    lower = {b for a in F for b in left(a)}
    assert lower <= F
    G = sorted(F-lower)
    seen, todo = set(G),list(G)
    while todo:
        for b in left(todo.pop()):
            if b not in seen:
                seen.add(b)
                todo.append(b)
    assert seen == F and len(F) > M
    mi,mz = n,n
    for i,a in enumerate(G):
        B = G[i:]
        I = (P[a]+P[B]-np.arange(n+1)).max(axis=1)
        Z = n-k[a]-k[B]+I
        mi,mz = min(mi,int(I.min())),min(mz,int(Z.min()))
    assert mi>=p and mz>=q
    print("CERTIFIED",n,p,q,"benchmark",M,"size",len(F),"pair minima",mi,mz,
          "generators (bit 0 = coordinate 1)",[hex(a) for a in G],flush=True)

def run(n,p,q,M,V,rects,P,k,seconds):
    # U is the mask of still-available membership Booleans. Initially U is
    # shifted; removing either shore preserves shift closure rank by rank.
    # At a conflict-free leaf assigning all of U true maximizes its size.
    deadline = monotonic()+seconds
    full = (1 << len(V))-1
    stack = [full]
    nodes = sizeleaves = matchleaves = 0
    while stack:
        if nodes % 32 == 0 and monotonic() >= deadline:
            return ("TIMEOUT",nodes,len(stack),sizeleaves,matchleaves)
        U = stack.pop()
        nodes += 1
        slack = U.bit_count()-M
        if slack<=0:
            sizeleaves += 1
            continue
        bestkey = (-1,-1)
        best = None
        examined = 0
        residual,loss = U,0
        for a,b in rects:
            A = U&a
            if not A: continue
            B = U&b
            if not B: continue
            i,j = A.bit_count(),B.bit_count()
            key = min(i,j),max(i,j)
            if key > bestkey:
                bestkey,best = key,(A,B) if i>=j else (B,A)
            # Disjoint complete bipartite subgraphs certify additive losses.
            l,r = residual&A,residual&B
            if l and r:
                loss += min(l.bit_count(),r.bit_count())
                if loss>=slack:
                    break
                residual ^= l|r
            examined += 1
            if examined>=48: break
        if loss>=slack:
            matchleaves += 1
        elif best is None:
            cert(n,p,q,M,V,U,P,k)
            return ("SAT",nodes)
        else:
            A,B = best
            stack.extend([U^B,U^A])
    return ("UNSAT",nodes,0,sizeleaves,matchleaves)

# Check the complete-bipartite representation independently against every
# prefix conflict for a small asymmetric instance before using it to prune.
n,p,q=8,2,3
x,k,P,Q=prepare(n)
ds=np.arange(n+1)
V=x[((2*P-ds).max(1)>=p)&((2*Q-ds).max(1)>=q)]
R=build(n,p,q,V,P,Q)
for i,a in enumerate(V):
    N=0
    for l,r in R:
        if l>>i&1: N|=r
        if r>>i&1: N|=l
    I=(P[a]+P[V]-ds).max(1)
    assert N==pack((I<p)|(n-k[a]-k[V]+I<q))
print("Biclique oracle OK:",len(V)**2,"ordered self-surviving pairs",flush=True)

start=monotonic()
for n in (14,15,16,17,18):
    x,k,P,Q=prepare(n)
    ds=np.arange(n+1)
    si=(2*P-ds).max(1)
    sz=(2*Q-ds).max(1)
    jobs=[]
    for p in range(2,n//2+1):
        for q in range(p,n-p+1):
            M,ss=benchmark(n,p,q)
            V=x[(si>=p)&(sz>=q)]
            if 450<len(V)<=7500:
                jobs.append(((p==q,len(ss)<2,p+q,p),p,q,M,ss,V))
    for _,p,q,M,ss,V in sorted(jobs,key=lambda z:z[0]):
        if monotonic()-start>265:
            print("UNSTARTED: overall budget reached",flush=True)
            raise SystemExit
        t=monotonic()
        R=build(n,p,q,V,P,Q)
        result=run(n,p,q,M,V,R,P,k,8 if n<=15 else 3)
        print((n,p,q),"M",M,"splits",ss,"survivors",len(V),"rectangles",len(R),
              "(status,nodes,pending,size-prunes,matching-prunes)",result,
              "sec",round(monotonic()-t,2),flush=True)
        if result[0]=="SAT": raise SystemExit
```
