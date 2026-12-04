```python
from itertools import product
from collections import deque
from functools import reduce, lru_cache
from operator import and_
from time import monotonic

t0=monotonic()
def sat(x): return 15 if x.bit_count()>=3 else x
def masks(c): return [1<<c]+[(1<<c)|(1<<d) for d in range(4) if d!=c]+[15]
S=[(u,r,a,b) for u,r in product(range(4),repeat=2) for a in masks(r) for b in masks(u)]
ix={s:i for i,s in enumerate(S)}
def bits(x):
    while x:
        d=x&-x; yield d.bit_length()-1; x-=d
def lower(u,r,a,b):
    return sum(1<<ix[u,r,x,y] for x in masks(r) if x&a==x
               for y in masks(u) if y&b==y)
D=tuple(lower(*s) for s in S)
def edge(u,r,a,b): return D[ix[u,r,sat(a),sat(b)]]
def step(h):
    rows=[]
    for u,r,a,b in S:
        z=0
        for v in range(4):
            if sat(a|h|(1<<v))==15:
                z|=edge(v,r,(1<<u)|(1<<r),b|(1<<v))
        rows.append(z)
    return tuple(rows)
C=step(0); H=step(8)
R=tuple(reduce(int.__or__,(edge(u,v,a|(1<<v),(1<<u)|(1<<r)) for v in range(4)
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
def wrap(A):
    @lru_cache(None)
    def back(u,old,row):
        z=0
        for i in bits(row): z|=ret(u,old,i)
        return z
    out=[]
    for u,r,a,b in S:
        ans=0
        for v in range(4):
            j=ix[v,r,sat((1<<u)|(1<<r)),sat(b|(1<<v))]
            ans|=back(u,sat(a|(1<<v)),A[j])
        out.append(ans)
    return tuple(out)
def common(L): return tuple(reduce(and_,z) for z in zip(*L))
bare=paths([(0,C),(1,R)])
E=[common([wrap(A) for A in F]) for F in bare[1:]]
nested=paths([(0,C),(1,R)]+list(enumerate(E,1)))
print("lower-supply closure",list(map(len,bare)),list(map(mass,E)),list(map(len,nested)),
      [all(le(e,wrap(g)) for g in f) for e,f in zip(E,nested[1:])],flush=True)

# In one block both facial link cycles have noninterleaving private arcs.
# Even for two quadrangles sharing an edge one can choose 3+3 distinct
# neighbors in two successive perimeter intervals. Use the same hub color
# and repeat 012 on the six selected neighbors; no other chord is needed.
p=(2,0,1,3)
def pm(a): return sum(1<<p[j] for j in range(4) if a>>j&1)
back=[1<<ix[p[u],p[r],pm(a),pm(b)] for u,r,a,b in S[100:200]]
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
print("one segment",list(map(len,M)),round(monotonic()-t0,2),flush=True)
def join(L,R):
    out=[]
    for k in range(4):
        T=mini(post(A,B) for i in range(4) for j in range(4) if min(3,i+j)==k
               for A in L[i] for B in R[j])
        out.append(T)
        print("joined",k,len(T),"entry range",(min(map(mass,T)),max(map(mass,T))),
              "seconds",round(monotonic()-t0,2),flush=True)
    return out
MM=join(M,M)
# Cheap sufficient six-segment test: all three two-segment factors preserve
# some common nonempty set on the diagonal, including progress-zero words.
def diag(A): return sum(1<<i for i,row in enumerate(A) if row>>i&1)
def minsets(X):
    keep=[]
    for x in sorted(set(X),key=int.bit_count):
        if not any(y&x==y for y in keep): keep.append(x)
    return keep
di=[minsets(map(diag,T)) for T in MM]
fail=0; total=0
for i,j,k in product(range(4),repeat=3):
    if i+j+k<3: continue
    for a,b,c in product(di[i],di[j],di[k]):
        total+=1; fail+=not(a&b&c)
print("minimal diagonal sets",list(map(len,di)),"six-segment diagonal misses",fail,"of",total)
```
