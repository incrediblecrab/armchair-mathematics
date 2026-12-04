```python
from itertools import product, permutations
from collections import deque, Counter
from functools import reduce, lru_cache
from operator import and_

def sat(x): return 15 if x.bit_count() >= 3 else x
def masks(c): return [1<<c]+[(1<<c)|(1<<d) for d in range(4) if d!=c]+[15]
S=[(u,r,a,b) for u,r in product(range(4),repeat=2) for a in masks(r) for b in masks(u)]
ix={s:i for i,s in enumerate(S)}
def bit(u,r,a,b): return 1<<ix[u,r,sat(a),sat(b)]
I=tuple(1<<i for i in range(400))
def core(h=0):
    return tuple(sum(bit(v,r,(1<<u)|(1<<r),b|(1<<v)) for v in range(4)
                     if sat(a|h|(1<<v))==15) for u,r,a,b in S)
C=core()
R=tuple(sum(bit(u,v,a|(1<<v),(1<<u)|(1<<r)) for v in range(4)
            if sat(b|(1<<v))==15) for u,r,a,b in S)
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
    F=[[I],[],[],[]]; q=deque([(0,I)])
    while q:
        i,A=q.popleft()
        if A not in F[i]: continue
        for j,B in letters:
            k=min(3,i+j); T=post(A,B)
            if add(F[k],T): q.append((k,T))
    return F
def bits(x):
    while x:
        d=x&-x; yield d.bit_length()-1; x-=d
@lru_cache(None)
def reenter(u,old,i):
    v,r,a,b=S[i]
    return bit(u,r,old|(1<<v)|(1<<r),b|(1<<u)) if sat(a|(1<<u))==15 else 0
def wrap(A):
    @lru_cache(None)
    def back(u,old,row):
        v=0
        for i in bits(row): v|=reenter(u,old,i)
        return v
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
print("gap minima",list(map(len,nested)),flush=True)
def perm(s,p):
    def mask(x): return sum(1<<p[j] for j in range(4) if x>>j&1)
    u,r,a,b=s
    return p[u],p[r],mask(a),mask(b)
P=list(permutations(range(4)))
for n,A in enumerate(E,1):
    pairs={(i,j) for i,x in enumerate(A) for j in bits(x)}
    reps=[]
    while pairs:
        i,j=min(pairs); reps.append((i,j))
        orb={(ix[perm(S[i],p)],ix[perm(S[j],p)]) for p in P}
        assert orb <= pairs
        pairs-=orb
    print("E",n,"orbit reps",reps,flush=True)
# All marked departures with hub color 3, rotating 012 on successive marks.
p=(2,0,1,3)
back=[ix[perm(s,p)] for s in S[100:200]]
def segment(G):
    A=post(core(8)[:100],G)
    return tuple(sum(1<<back[i] for i in bits((x>>100)&((1<<100)-1))) for x in A)
def mini(seq):
    out=[]
    for T in sorted(set(seq), key=mass):
        if not any(le(A,T) for A in out): out.append(T)
    return out
M=[mini(segment(G) for G in group) for group in nested]
print("segment antichains",[(len(f),min(map(mass,f)),max(map(mass,f))) for f in M],flush=True)
# Find a common invariant after several segments, allowing all letter words.
# Start and end at a fixed rim color, with no guessed supply beyond the active edge.
for r in range(4):
    i0=ix[0,r,1<<r,1]
    end=sum(1<<i for i,(u,v,a,b) in enumerate(S[:100]) if v==r)
    F={(0,1<<i0)}
    for t in range(1,7):
        groups=[set() for _ in range(4)]
        for k,x in F:
            for j,f in enumerate(M):
                for B in f:
                    groups[min(3,k+j)].add(post((x,),B)[0])
        F=set()
        for k,g in enumerate(groups):
            keep=[]
            for x in sorted(g,key=int.bit_count):
                if not any(y&x==y for y in keep): keep.append(x)
            F.update((k,x) for x in keep)
        if t in (3,6):
            xs=[x for k,x in F if k==3]
            print("fixed initial rim",r,"marks",t,"min sets",len(xs),
                  "empty",0 in xs,"all return",all(x&end for x in xs),flush=True)
```
