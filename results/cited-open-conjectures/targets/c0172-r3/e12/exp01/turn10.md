```python
from itertools import permutations, product
from functools import reduce, lru_cache
from operator import or_
from collections import deque
from time import monotonic

t = monotonic()
def sat(a): return 15 if a.bit_count() >= 3 else a
def masks(c): return [1<<c]+[(1<<c)|(1<<d) for d in range(4) if d!=c]+[15]
S=[(u,r,a,b) for u,r in product(range(4),repeat=2) for a in masks(r) for b in masks(u)]
ix={s:i for i,s in enumerate(S)}
def bits(x):
    while x:
        d=x&-x; yield d.bit_length()-1; x-=d
def lower(u,r,a,b):
    a,b=sat(a),sat(b)
    return sum(1<<ix[u,r,x,y] for x in masks(r) if x&a==x for y in masks(u) if y&b==y)
D=tuple(lower(*s) for s in S)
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
def step(h):
    return tuple(reduce(or_,(lower(v,r,(1<<u)|(1<<r),b|(1<<v)) for v in range(4)
                  if sat(a|h|(1<<v))==15),0) for u,r,a,b in S)
C,H=step(0),step(8)
R=tuple(reduce(or_,(lower(u,v,a|(1<<v),(1<<u)|(1<<r)) for v in range(4)
                    if sat(b|(1<<v))==15),0) for u,r,a,b in S)
letters=[(0,C),(1,R),(1,small),(2,small),(3,large)]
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
q=deque([(0,D)]); gaps=[[D],[],[],[]]
while q:
    i,A=q.popleft()
    if A not in gaps[i]: continue
    for k,B in letters:
        j=min(3,i+k); T=post(A,B)
        if not any(le(X,T) for X in gaps[j]):
            gaps[j]=[X for X in gaps[j] if not le(T,X)]+[T]
            q.append((j,T))
assert D in gaps[0]
incl=0
for i,f in enumerate(gaps):
    for A in f:
        for k,B in letters:
            assert any(le(X,post(A,B)) for X in gaps[min(3,i+k)])
            incl+=1
# Independent wrap check: test only generator pairs, computing backward sets
# directly, without forming a wrapped relation or intersecting such relations.
def inout(i,j):
    u,r,a,b=S[i]
    out=[]
    for v in range(4):
        old=sat(a|(1<<v))
        entry=ix[v,r,sat((1<<u)|(1<<r)),sat(b|(1<<v))]
        good=0
        for n,(w,z,c,d) in enumerate(S):
            if sat(c|(1<<u))==15 and lower(u,z,old|(1<<w)|(1<<z),d|(1<<u))>>j&1:
                good |= 1<<n
        out.append((entry,good))
    return out
checks=0
for k in (1,2,3):
    for i,j in (hard if k==3 else [(25,74)]):
        opts=inout(i,j)
        for A in gaps[k]:
            assert any(A[n]&y for n,y in opts)
            checks+=1
print("generated excursion sizes",mass(small),mass(large),"gap minima",list(map(len,gaps)),
      "one-letter inclusions",incl,"wrap generator checks",checks,flush=True)

# Independently close a root block with only one marked hub after replacing
# a descendant hub-containing excursion by its certified ordinary relation.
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
    for T in sorted(set(seq),key=mass):
        if not any(le(A,T) for A in out): out.append(T)
    return out
M=[mini(segment(G) for G in f) for f in gaps]
MM=[mini(post(A,B) for i,j in product(range(4),repeat=2) if min(3,i+j)==k
         for A in M[i] for B in M[j]) for k in range(4)]
def transpose(A):
    B=[0]*100
    for i,row in enumerate(A):
        for j in bits(row): B[j]|=1<<i
    return B
def pack(A):
    return int.from_bytes(b''.join(x.to_bytes(13,'little') for x in A),'little')
P=[[pack(A) for A in f] for f in MM]
Q=[[pack(transpose(A)) for A in f] for f in M]
vals=[(a&b).bit_count() for i,j in product(range(4),repeat=2) if i+j>=3
      for a,b in product(P[i],Q[j])]
print("root closure: single/double minima",list(map(len,M)),list(map(len,MM)),
      "tested pairs",len(vals),"misses",vals.count(0),"minimum compatible state pairs",min(vals),
      "elapsed",round(monotonic()-t,1))
```
