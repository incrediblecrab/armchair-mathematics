```python
from itertools import product, permutations
from collections import deque, Counter
from functools import reduce, lru_cache
from operator import or_, and_
from time import monotonic
import numpy as np

start=monotonic()
def sat(x): return 15 if x.bit_count()>=3 else x
def masks(c): return [1<<c]+[(1<<c)|(1<<d) for d in range(4) if d!=c]+[15]
S=[(u,r,a,b) for u,r in product(range(4),repeat=2) for a in masks(r) for b in masks(u)]
ix={s:i for i,s in enumerate(S)}
def bits(x):
    while x:
        d=x&-x; yield d.bit_length()-1; x-=d
D=tuple(sum(1<<ix[u,r,x,y] for x in masks(r) if x&a==x for y in masks(u) if y&b==y)
        for u,r,a,b in S)
def edge(u,r,a,b): return D[ix[u,r,sat(a),sat(b)]]
def step(h):
    return tuple(reduce(or_,(edge(v,r,(1<<u)|(1<<r),b|(1<<v)) for v in range(4)
                  if sat(a|h|(1<<v))==15),0) for u,r,a,b in S)
C=step(0); H=[step(1<<h)[:100] for h in range(4)]
R=tuple(reduce(or_,(edge(u,v,a|(1<<v),(1<<u)|(1<<r)) for v in range(4)
                    if sat(b|(1<<v))==15),0) for u,r,a,b in S)
def post(A,B):
    cache={0:0}
    def image(x):
        if x not in cache:
            z=x; v=0
            while z not in cache:
                d=z&-z; v|=B[d.bit_length()-1]; z-=d
            cache[x]=v|cache[z]
        return cache[x]
    return tuple(map(image,A))
def le(A,B): return all(x&y==x for x,y in zip(A,B))
def mass(A): return sum(x.bit_count() for x in A)
def add(F,A,w):
    if any(le(B,A) for B in F): return False
    for B in [B for B in F if le(A,B)]: del F[B]
    F[A]=w; return True
def paths(letters):
    F=[{D:""},{},{},{}]; q=deque([(0,D)])
    while q:
        i,A=q.popleft()
        if A not in F[i]: continue
        w=F[i][A]
        for j,B,s in letters:
            k=min(3,i+j); T=post(A,B)
            if add(F[k],T,w+s): q.append((k,T))
    return F
@lru_cache(None)
def ret(u,old,i):
    v,r,a,b=S[i]
    return edge(u,r,old|(1<<v)|(1<<r),b|(1<<u)) if sat(a|(1<<u))==15 else 0
def leave(i):
    u,r,a,b=S[i]
    return [(sat(a|(1<<v)),ix[v,r,sat((1<<u)|(1<<r)),sat(b|(1<<v))]) for v in range(4)]
def wrap(A):
    @lru_cache(None)
    def back(u,old,row): return reduce(or_,(ret(u,old,i) for i in bits(row)),0)
    return tuple(reduce(or_,(back(S[i][0],old,A[v]) for old,v in leave(i)),0)
                 for i in range(400))
def common(L): return tuple(reduce(and_,z) for z in zip(*L))
letters=[(0,C,"C"),(1,R,"R")]
bare=paths(letters)
E=[common([wrap(A) for A in F]) for F in bare[1:]]
nested=paths(letters+[(k,E[k-1],str(k)) for k in range(1,4)])
def pm(a,p): return sum(1<<p[j] for j in range(4) if a>>j&1)
def ps(s,p):
    u,r,a,b=s
    return ix[p[u],p[r],pm(a,p),pm(b,p)]
p=(2,0,1,3)
back=[1<<ps(s,p) for s in S[100:200]]
def segment(G,h):
    A=post(H[h],G)
    cache={}
    def perm(x):
        x=(x>>100)&((1<<100)-1)
        if x not in cache: cache[x]=sum(back[i] for i in bits(x))
        return cache[x]
    return tuple(map(perm,A))
def mini(seq):
    seen=dict(seq); out={}
    for A in sorted(seen,key=mass):
        if not any(le(B,A) for B in out): out[A]=seen[A]
    return out
perm=np.array([[ps(s,g) for s in S] for g in permutations(range(4))],dtype=np.int32)
canon=np.arange(160000,dtype=np.int32).reshape(400,400)
for f in perm: canon=np.minimum(canon,400*f[:,None]+f[None,:])
reps,orbit=np.unique(canon,return_inverse=True)
orbit=orbit.reshape(400,400); O=len(reps)
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def sym(A):
    raw=b''.join(x.to_bytes(50,'little') for x in A)
    v=np.unpackbits(np.frombuffer(raw,np.uint8),bitorder="little")
    return pack(np.bincount(orbit[:100].ravel()[v.astype(bool)],minlength=O)>0)
def minsets(seq):
    seen=dict(seq); out={}
    for A in sorted(seen,key=int.bit_count):
        if not any(x&A==x for x in out): out[A]=seen[A]
    return out
end=[tuple(edge(u,r,a|(1<<h),b) for s in S[:100] for u,r,a,b in [S[ps(s,p)]])
     for h in range(4)]
@lru_cache(maxsize=16384)
def rectangle(a,b):
    if not a or not b: return 0
    ids=orbit[np.ix_(list(bits(a)),list(bits(b)))].ravel()
    return pack(np.bincount(ids,minlength=O)>0)
i,j=25,74
u=S[i][0]; L=leave(i)
targets=[sum(1<<q for q in range(400) if ret(u,old,q)>>j&1) for old,v in L]
def pull(A):
    memo={y:sum(1<<v for v,x in enumerate(A) if x&y) for y in set(targets)}
    return tuple(memo[y] for y in targets)
pref=[mini((tuple(A[v] for old,v in L),w) for A,w in f.items()) for f in nested]
suff=[mini((pull(A),w) for A,w in f.items()) for f in nested]
M=[mini((segment(G,3),s) for G,s in f.items()) for f in nested]
MM=[mini((post(A,B),(s,t)) for a,b in product(range(4),repeat=2) if min(3,a+b)==k
         for A,s in M[a].items() for B,t in M[b].items()) for k in range(4)]
T=[minsets((sym(post(A,end[3])),w) for A,w in f.items()) for f in MM]
# Only these context masks need retesting. Use the actual gap minima, not
# witness words for colored or palette-symmetrized antichain representatives.
crit=[{} for _ in range(4)]
for a,c in product(range(4),repeat=2):
    X=minsets((reduce(or_,(rectangle(x,y) for x,y in zip(A,B)),0),(s,t))
              for A,s in pref[a].items() for B,t in suff[c].items())
    for k in range(4):
        if a+c+k==0: continue
        for x,w in X.items():
            if any(not x&y for y in T[k]): crit[k][x]=(a,c,*w)
print("critical contexts by middle progress",list(map(len,crit)),flush=True)
rows=[[(w,[segment(G,h) for h in range(4)]) for G,w in f.items()] for f in nested]
counts=Counter(); fails=Counter(); examples=[]
@lru_cache(maxsize=12000)
def triple(A,B,h): return sym(post(post(A,B),end[h]))
for a,b in product(range(4),repeat=2):
    k=min(3,a+b)
    if not crit[k]: continue
    for (s,A),(t,B) in product(rows[a],rows[b]):
        y=triple(A[3],B[3],3)
        uncovered=[x for x in crit[k] if not x&y]
        counts['distinct_hub_misses']+=len(uncovered)
        if not uncovered: continue
        for h in range(3):
            y|=triple(A[h],B[p[h]],h)
            uncovered=[x for x in uncovered if not x&y]
            if not uncovered: break
        for x in uncovered:
            ap,cs,prefix,suffix=crit[k][x]
            fails[ap,a,b,cs]+=1
            if len(examples)<30: examples.append((prefix,s,t,suffix))
        counts['flexible_hub_misses']+=len(uncovered)
print("full gap-pair recheck",dict(counts),"fail strata",dict(fails),
      "elapsed",round(monotonic()-start,1),flush=True)
for w in examples: print("prefix, first gap, second gap, suffix",w)
```
