```python
from itertools import product, permutations
from collections import deque, Counter
from functools import reduce, lru_cache
from operator import and_, or_
from time import monotonic

t=monotonic()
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
def wrap(A):
    @lru_cache(None)
    def back(u,old,row):
        return reduce(or_,(ret(u,old,i) for i in bits(row)),0)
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
def join(L,R):
    return [mini(post(A,B) for i,j in product(range(4),repeat=2) if min(3,i+j)==k
                 for A in L[i] for B in R[j]) for k in range(4)]
MM=join(M,M)
MMM=join(MM,M)
print("triple antichains",list(map(len,MMM)),round(monotonic()-t,2),flush=True)
# Concatenating two triples restores the actual color names, since p^3=id.
# A closed assignment exists iff the first relation overlaps the transpose of the second.
def transpose(A):
    out=[0]*100
    for i,row in enumerate(A):
        for j in bits(row): out[j]|=1<<i
    return out
def pack(A):
    return int.from_bytes(b''.join(x.to_bytes(13,'little') for x in A),'little')
P=[[pack(A) for A in f] for f in MMM]
Q=[[pack(transpose(A)) for A in f] for f in MMM]
total=bad=0; minpairs=10001
for i,j in product(range(4),repeat=2):
    if i+j<3: continue
    for a,b in product(P[i],Q[j]):
        n=(a&b).bit_count()
        total+=1; bad+=n==0; minpairs=min(minpairs,n)
print("same-block six marks: ordered cases, failures, min joint state pairs",
      total,bad,minpairs,round(monotonic()-t,2),flush=True)

# For the different-block test compress each required excursion relation to
# its hardest input/output pairs up to color permutation and supply monotonicity.
perms=[[ps(s,p) for s in S] for p in permutations(range(4))]
for k,A in enumerate(E,1):
    raw=[(i,j) for i,row in enumerate(A) for j in bits(row)]
    hard=[]
    for i,j in raw:
        if any(ii!=i and A[ii]>>j&1 for ii in bits(D[i])): continue
        if any(jj!=j and D[jj]>>j&1 for jj in bits(A[i])): continue
        if (i,j)==min((pi[i],pi[j]) for pi in perms): hard.append((i,j))
    print("excursion",k,"irredundant pair orbits",len(hard),hard,flush=True)
```
