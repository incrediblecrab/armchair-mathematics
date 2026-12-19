```python
from itertools import product, permutations
from collections import deque
from functools import reduce, lru_cache
from operator import or_
from time import monotonic
import numpy as np

start = monotonic()
def sat(x): return 15 if x.bit_count() >= 3 else x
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
C=step(0)
R=tuple(reduce(or_,(edge(u,v,a|(1<<v),(1<<u)|(1<<r)) for v in range(4)
                    if sat(b|(1<<v))==15),0) for u,r,a,b in S)
def pm(a,p): return sum(1<<p[j] for j in range(4) if a>>j&1)
def ps(s,p):
    u,r,a,b=s
    return ix[p[u],p[r],pm(a,p),pm(b,p)]
perms=[[ps(s,p) for s in S] for p in permutations(range(4))]
hard=[(25,39),(25,74),(26,32),(27,32),(27,33),(30,49),(35,49)]
def generate(pairs):
    rows=[0]*400
    for i,j in pairs:
        for p in perms: rows[p[i]] |= D[p[j]]
    return tuple(reduce(or_,(rows[j] for j in bits(d)),0) for d in D)
small,large=generate([(25,74)]),generate(hard)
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
def mini(seq):
    out=[]
    for A in sorted(set(seq),key=mass):
        if not any(le(B,A) for B in out): out.append(A)
    return out
letters=[(0,C),(1,R),(1,small),(2,small),(3,large)]
G=[[D],[],[],[]]; q=deque([(0,D)])
while q:
    i,A=q.popleft()
    if A not in G[i]: continue
    for j,B in letters:
        k=min(3,i+j); T=post(A,B)
        if not any(le(X,T) for X in G[k]):
            G[k]=[X for X in G[k] if not le(T,X)]+[T]
            q.append((k,T))
assert list(map(len,G))==[4,25,76,110]
p=(2,0,1,3)
back=[1<<ps(s,p) for s in S[100:200]]
H=[step(1<<h)[:100] for h in range(4)]
def segment(A,h):
    cache={}
    def restrict(x):
        x=(x>>100)&((1<<100)-1)
        if x not in cache: cache[x]=sum(back[i] for i in bits(x))
        return cache[x]
    return tuple(map(restrict,post(H[h],A)))
end=[tuple(edge(u,r,a|(1<<h),b) for s in S[:100] for u,r,a,b in [S[ps(s,p)]])
     for h in range(4)]
perm=np.array(perms,dtype=np.int32)
canon=np.arange(160000,dtype=np.int32).reshape(400,400)
for f in perm: canon=np.minimum(canon,400*f[:,None]+f[None,:])
reps,orbit=np.unique(canon,return_inverse=True)
orbit=orbit.reshape(400,400); O=len(reps)
assert O==6996
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
ids=orbit[:100].ravel()
def sym(A):
    raw=b''.join(x.to_bytes(50,'little') for x in A)
    v=np.unpackbits(np.frombuffer(raw,np.uint8),bitorder="little").astype(bool)
    return pack(np.bincount(ids[v],minlength=O)>0)
def minsets(seq):
    out=[]
    for x in sorted(set(seq),key=int.bit_count):
        if not any(x&y==y for y in out): out.append(x)
    return out

# Minimize componentwise for all FOUR choices of this one hub's color.
# Thus every surviving lower bound works simultaneously as a menu of options.
first=[]; second=[]
for group in G:
    L=[]; V=[]
    for A in group:
        s=[segment(A,h) for h in range(4)]
        L.append(sum(s,()))
        V.append(sum((post(s[p[h]],end[h]) for h in range(4)),()))
    first.append(mini(L)); second.append(mini(V))
print("joint four-choice segment minima",list(map(len,first)),list(map(len,second)),flush=True)
def chunks(A): return [A[i:i+100] for i in range(0,400,100)]
first=[[chunks(A) for A in group] for group in first]
second=[[chunks(A) for A in group] for group in second]
T=[[] for _ in range(4)]
examined=0
for k in range(4):
    for i,j in product(range(4),repeat=2):
        if min(3,i+j)!=k: continue
        for A,B in product(first[i],second[j]):
            examined+=1; x=0
            for h in (3,0,1,2):
                x |= sym(post(A[h],B[h]))
                if any(x&y==y for y in T[k]): break
            else:
                T[k]=[y for y in T[k] if y&x!=x]+[x]
    print("open decorated middle",k,"minima",len(T[k]),"min orbits",
          min(x.bit_count() for x in T[k]),"elapsed",round(monotonic()-start,1),flush=True)

# Check the fully flexible menu for EVERY admissible context, not just
# failed contexts from a more restrictive transfer.
@lru_cache(maxsize=16384)
def rectangle(a,b):
    if not a or not b: return 0
    z=orbit[np.ix_(list(bits(a)),list(bits(b)))].ravel()
    return pack(np.bincount(z,minlength=O)>0)
total=fail=0; smallest=O
for i,j in hard:
    u,r,a,b=S[i]
    entries=[]; targets=[]
    for v in range(4):
        old=sat(a|(1<<v))
        entries.append(ix[v,r,sat((1<<u)|(1<<r)),sat(b|(1<<v))])
        targets.append(sum(1<<q for q,(w,z,c,d) in enumerate(S)
                           if sat(c|(1<<u))==15 and
                           (edge(u,z,old|(1<<w)|(1<<z),d|(1<<u))>>j)&1))
    def pull(A):
        m={y:sum(1<<n for n,row in enumerate(A) if row&y) for y in set(targets)}
        return tuple(m[y] for y in targets)
    pref=[mini(tuple(A[n] for n in entries) for A in g) for g in G]
    suff=[mini(pull(A) for A in g) for g in G]
    count=bad=0; low=O
    for a,c in product(range(4),repeat=2):
        X=minsets(reduce(or_,(rectangle(x,y) for x,y in zip(A,B)),0)
                  for A,B in product(pref[a],suff[c]))
        for b in range(4):
            if a+b+c<(1 if (i,j)==(25,74) else 3): continue
            for x,y in product(X,T[b]):
                n=(x&y).bit_count()
                count+=1; bad+=n==0; low=min(low,n)
    print("generator",i,j,"checks",count,"misses",bad,"min orbits",low,flush=True)
    total+=count; fail+=bad; smallest=min(smallest,low)
print("joint segment products",examined,"decorated wrap checks",total,"misses",fail,
      "min orbits",smallest,"elapsed",round(monotonic()-start,1))
```
