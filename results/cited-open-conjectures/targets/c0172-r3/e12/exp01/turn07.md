```python
from itertools import product, permutations
from collections import deque
from functools import reduce, lru_cache
from operator import or_, and_
import numpy as np
from time import monotonic
start=monotonic()

def sat(x): return 15 if x.bit_count()>=3 else x
def masks(c): return [1<<c]+[(1<<c)|(1<<d) for d in range(4) if d!=c]+[15]
S=[(u,r,a,b) for u,r in product(range(4),repeat=2) for a in masks(r) for b in masks(u)]
ix={s:i for i,s in enumerate(S)}
def bits(x):
    while x:
        d=x&-x; yield d.bit_length()-1; x-=d
def lower(u,r,a,b):
    return sum(1<<ix[u,r,x,y] for x in masks(r) if x&a==x for y in masks(u) if y&b==y)
D=tuple(lower(*s) for s in S)
def edge(u,r,a,b): return D[ix[u,r,sat(a),sat(b)]]
def step(h):
    return tuple(reduce(or_,(edge(v,r,(1<<u)|(1<<r),b|(1<<v)) for v in range(4)
                  if sat(a|h|(1<<v))==15),0) for u,r,a,b in S)
C,H=step(0),step(8)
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
def add(F,A):
    if any(le(B,A) for B in F): return False
    F[:]=[B for B in F if not le(A,B)]; F.append(A); return True
def paths(letters):
    F=[[D],[],[],[]]; q=deque([(0,D)])
    while q:
        i,A=q.popleft()
        if A not in F[i]: continue
        for j,B in letters:
            k=min(3,i+j); T=post(A,B)
            if add(F[k],T): q.append((k,T))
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
bare=paths([(0,C),(1,R)])
E=[common([wrap(A) for A in F]) for F in bare[1:]]
nested=paths([(0,C),(1,R)]+list(enumerate(E,1)))
def pm(a,p): return sum(1<<p[j] for j in range(4) if a>>j&1)
def ps(s,p):
    u,r,a,b=s
    return ix[p[u],p[r],pm(a,p),pm(b,p)]
p=(2,0,1,3)
back=[1<<ps(s,p) for s in S[100:200]]
def segment(G):
    A=post(H[:100],G)
    cache={}
    def perm(x):
        x=(x>>100)&((1<<100)-1)
        if x not in cache: cache[x]=sum(back[i] for i in bits(x))
        return cache[x]
    return tuple(map(perm,A))
def mini(seq):
    out=[]
    for T in sorted(set(seq), key=mass):
        if not any(le(A,T) for A in out): out.append(T)
    return out
M=[mini(segment(G) for G in f) for f in nested]
MM=[mini(post(A,B) for i,j in product(range(4),repeat=2) if min(3,i+j)==k
         for A in M[i] for B in M[j]) for k in range(4)]
perm=np.array([[ps(s,g) for s in S] for g in permutations(range(4))],dtype=np.int32)
canon=np.arange(160000,dtype=np.int32).reshape(400,400)
for f in perm: canon=np.minimum(canon,400*f[:,None]+f[None,:])
reps,orbit=np.unique(canon,return_inverse=True)
orbit=orbit.reshape(400,400)
O=len(reps)
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def sym(A):
    raw=b''.join(x.to_bytes(50,'little') for x in A)
    v=np.unpackbits(np.frombuffer(raw,np.uint8),bitorder="little")
    return pack(np.bincount(orbit[:100].ravel()[v.astype(bool)],minlength=O)>0)
def minima(xs):
    out=[]
    for x in sorted(set(xs),key=int.bit_count):
        if not any(x&y==y for y in out): out.append(x)
    return out
# Two departures pin 0 and 1. At mark 2 add its hub's contribution
# without departing: the next core edge is allowed to be the return edge.
end=tuple(edge(*((lambda s:(s[0],s[1],s[2]|8,s[3]))(S[ps(s,p)]))) for s in S[:100])
T=[minima(sym(post(A,end)) for A in group) for group in MM]
print("open three-mark relation minima",list(map(len,T)),flush=True)

hard=[(25,39),(25,74),(26,32),(27,32),(27,33),(30,49),(35,49)]
@lru_cache(None)
def retmask(u,old,j):
    return sum(1<<q for q in range(400) if ret(u,old,q)>>j&1)
@lru_cache(None)
def contextprofiles(i,j):
    u=S[i][0]
    L=leave(i)
    pref=[mini(tuple(A[v] for old,v in L) for A in f) for f in nested]
    targets=[retmask(u,old,j) for old,v in L]
    suff=[]
    for f in nested:
        def pull(A):
            memo={}
            for y in set(targets):
                memo[y]=sum(1<<v for v,x in enumerate(A) if x&y)
            return tuple(memo[y] for y in targets)
        suff.append(mini(pull(A) for A in f))
    return pref,suff
@lru_cache(maxsize=16384)
def rectangle(a,b):
    if not a or not b: return 0
    ids=orbit[np.ix_(list(bits(a)),list(bits(b)))].ravel()
    return pack(np.bincount(ids,minlength=O)>0)
for i,j in hard:
    pref,suff=contextprofiles(i,j)
    print("required",i,j,"prefix/suffix mins",list(map(len,pref)),list(map(len,suff)),flush=True)
    total=bad=0; smallest=O
    for a,c in product(range(4),repeat=2):
        applicable=[b for b in range(4) if a+b+c>=3 or ((i,j)==(25,74) and a+b+c>0)]
        if not applicable: continue
        contexts=minima(reduce(or_,(rectangle(x,y) for x,y in zip(A,B)),0)
                        for A,B in product(pref[a],suff[c]))
        for b in applicable:
            for x,y in product(contexts,T[b]):
                n=(x&y).bit_count()
                total+=1; bad+=n==0; smallest=min(smallest,n)
    print("decorated excursion checks, misses, minimum joint pair orbits",total,bad,smallest,
          "elapsed",round(monotonic()-start,2),flush=True)
```
