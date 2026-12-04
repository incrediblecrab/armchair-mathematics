```python
from functools import lru_cache
from itertools import permutations
from collections import Counter
from time import monotonic

# Seek one core coloring that works for EVERY subset of marked triangles.
# On a polygon triangulation this suffices: make the core proper and meet
# the off-path thresholds already before marking. Test arbitrary polygon
# size by closure, not by extrapolating finite-order counts.
pairs=list(permutations(range(4),2))
I={p:i for i,p in enumerate(pairs)}
down=[sum(1<<j for j in range(16) if j&i==j) for i in range(16)]
@lru_cache(None)
def maxima(table):
    return tuple(i for i in range(16) if table>>i&1 and
                 all((not table>>j&1) or i&j!=i for j in range(i+1,16)))
def unpack(x,y,i):
    a,b=sorted(set(range(4))-{x,y})
    def extra(k):
        return ((k&1)<<a)|(((k>>1)&1)<<b)
    return (1<<y)|extra(i&3),(1<<x)|extra(i>>2)
def pack(x,y,M,N):
    a,b=sorted(set(range(4))-{x,y})
    def ex(n):
        return (n>>a&1)|((n>>b&1)<<1)
    return ex(M)|(ex(N)<<2)
@lru_cache(None)
def local(x,y,z,t,L,R):
    res=0
    for i in maxima(L):
        M,Y=unpack(x,y,i)
        for j in maxima(R):
            Y1,N=unpack(y,z,j)
            if (Y|Y1).bit_count()>=t:
                res |= down[pack(x,z,M|(1<<z),N|(1<<x))]
    return res

def leaf(s,t):
    T=tuple(int(not ((s and x==3) or (t and y==3))) for x,y in pairs)
    return s,t,1,1,T

def join(A,B):
    s,h,d,e,L=A
    hh,t,g,k,R=B
    assert h==hh
    need=0 if h else min(3,e+g)
    out=[]
    for x,z in pairs:
        val=0
        for y in range(4):
            if y!=x and y!=z:
                val |= local(x,y,z,need,L[I[x,y]],R[I[y,z]])
        out.append(val)
    return s,t,min(3,d+1),min(3,k+1),tuple(out)

def accepts(A):
    s,t,d,e,T=A
    for tab,(x,y) in zip(T,pairs):
        for i in maxima(tab):
            M,N=unpack(x,y,i)
            if (s or M.bit_count()>=d) and (t or N.bit_count()>=e):
                return True
    return False

# Root edge endpoints are a,b. The exposed arc is ordered from a to b,
# with labels 1*0* (on-path, off-path). A nonleaf consists of triangle
# a,c,b and independent branches ac,cb. Neighbor sets at c are disjoint.
# Keep the least permissive reachable tables within each endpoint/degrees
# class; join and final acceptance are monotone in both input tables.
pool={}
rep={}
def insert(S,shape):
    group=pool.setdefault(S[:4],set())
    V=S[4]
    def sub(U,V):
        return all(a&b==a for a,b in zip(U,V))
    if any(sub(U,V) for U in group):
        return False
    group.difference_update([U for U in group if sub(V,U)])
    group.add(V)
    rep[S]=shape
    return True

for s,t in [(1,1),(1,0),(0,0)]:
    insert(leaf(s,t),(s,t))

def realize(shape):
    F=[]; status=[]
    def f(node):
        if isinstance(node[0],int):
            s,t=node
            if status:
                assert status[-1]==s
            else:
                status.append(s)
            status.append(t)
            return len(status)-2,len(status)-1
        a,c=f(node[0]); d,b=f(node[1]); assert c==d
        F.append((a,c,b))
        return a,b
    f(shape)
    return F,status

done=set()
t0=monotonic()
for it in range(50):
    states=[key+(T,) for key,group in pool.items() for T in group]
    changes=0
    for A in states:
        for B in states:
            if A[1]!=B[0] or (A,B) in done:
                continue
            done.add((A,B))
            S=join(A,B)
            if not accepts(S):
                F,st=realize((rep[A],rep[B]))
                print("Strict simultaneous-witness test failed, NOT a conjecture counterexample:",
                      "triangles",F,"on_path",[j for j,h in enumerate(st) if h],flush=True)
                raise SystemExit
            changes+=insert(S,(rep[A],rep[B]))
    print("round",it+1,"active",len(states),"generated pairs cumulative",len(done),
          "insertions",changes,"seconds",round(monotonic()-t0,2),flush=True)
    if not changes:
        print("FIXED POINT: all triangulated polygon cores, all consecutive paths, all face markings.")
        print("minimal tables by terminal status",dict(Counter((s,t) for s,t,d,e,T in states)))
        break
    if monotonic()-t0>200:
        print("Stopped between rounds; no fixed-point claim.")
        break
```
