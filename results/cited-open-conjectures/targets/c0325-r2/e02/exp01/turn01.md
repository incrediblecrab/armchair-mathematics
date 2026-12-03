```python
from itertools import combinations, product
from collections import Counter, deque
from functools import lru_cache

# C(15,9)+...+C(15,12)=9828. Test the reproducible 15-plane H3 catalogue;
# do not assume it is the catalogue in the log.
# A pair (a,b) represents a+b*phi, phi^2=phi+1.
Z, I, P = (0,0), (1,0), (0,1)
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[0],-x[1])
def sub(x,y): return add(x,neg(y))
def mul(x,y):
    a,b=x; c,d=y
    return (a*c+b*d,a*d+b*c+b*d)
def sgn(x):
    a,b=x; u=2*a+b
    if not b: return (u>0)-(u<0)
    if not u or (u>0)==(b>0): return 1 if b>0 else -1
    return (1 if u>0 else -1) * (1 if u*u>5*b*b else -1)
G=(( (2,0),neg(P),Z),(neg(P),(2,0),neg(I)),(Z,neg(I),(2,0)))
def dot(x,y):
    z=Z
    for a,b in zip(x,y): z=add(z,mul(a,b))
    return z
def cross(x,y):
    return tuple(sub(mul(x[(i+1)%3],y[(i+2)%3]),mul(x[(i+2)%3],y[(i+1)%3])) for i in range(3))
def refl(v,i):
    w=list(v); w[i]=sub(v[i],dot(v,G[i])); return tuple(w)
def opposite(v): return tuple(map(neg,v))
def orbit(start,steps):
    have={start}; q=deque([start])
    while q:
        for x in steps(q.popleft()):
            if x not in have: have.add(x); q.append(x)
    return have
roots=orbit((I,Z,Z),lambda v:(refl(v,i) for i in range(3)))
A=sorted(v for v in roots if all(sgn(x)>=0 for x in v))
assert len(roots)==30 and len(A)==15
N=len(A); ALL=(1<<N)-1
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
perms=[]; flips=[]
for i in range(3):
    dst=[]; flip=0
    for v in A:
        w=refl(v,i); minus=w not in A
        j=A.index(opposite(w) if minus else w); dst.append(j)
        if minus: flip|=1<<j
    tab=[0]*(1<<N)
    for m in range(1,1<<N):
        b=m&-m; tab[m]=tab[m-b]|(1<<dst[b.bit_length()-1])
    perms.append(tab); flips.append(flip)
topes=orbit(0,lambda m:(p[m]^f for p,f in zip(perms,flips)))
assert len(topes)==120 and all((m^ALL) in topes for m in topes)
lines=set()
for v,w in combinations(A,2):
    d=cross(v,w)
    lines.add(sum(1<<i for i,a in enumerate(A) if dot(d,a)==Z))
print("H3 plane order (simple-root coordinates a+b*phi):", A)
print("rank-two flats by size:",sorted(Counter(m.bit_count() for m in lines).items()))

def partitions(E,h,L):
    # On a flat through h the other colors agree (transversal independence).
    # Off h, a two-point flat forces opposite colors. Solve these XORs first.
    hb=1<<h; adj={i:[] for i in bits(E^hb)}; higher=[]
    for f in L:
        if f&hb:
            ids=list(bits(f^hb)); edges=((ids[0],j,0) for j in ids[1:])
        elif f.bit_count()==2:
            i,j=bits(f); edges=[(i,j,1)]
        else:
            higher.append(f); continue
        for i,j,p in edges: adj[i].append((j,p)); adj[j].append((i,p))
    seen={}; comp=[]
    for i in adj:
        if i in seen: continue
        masks=[0,0]; seen[i]=0; q=[i]
        while q:
            j=q.pop(); c=seen[j]; masks[c]|=1<<j
            for k,p in adj[j]:
                if k not in seen: seen[k]=c^p; q.append(k)
                elif seen[k]!=(c^p): return
        comp.append(masks)
    for rest in product((0,1),repeat=len(comp)-1):
        red=sum(pair[b] for pair,b in zip(comp,(0,)+rest)); blue=E^hb^red
        if red and blue and all(min((f&red).bit_count(),(f&blue).bit_count())==1 for f in higher):
            yield red,blue

def target(a,b):
    return tuple(sum(0<=j-i<=b for i in range(a+1)) for j in range(a+b+1))
def join_failure(T,B,E):
    M={r^B for r in T}
    for u in {x|y for x,y in combinations(M,2)}-M:
        c=E
        for z in M:
            if z&u==u: c&=z
        if c not in M: return u,c
    return None

visited=set(); by_size=Counter(); nparts=Counter(); profile=Counter()
nice_total=pair_total=0; survivors=[]; example=None
for n in range(9,13):
    for ids in combinations(range(N),n):
        E=sum(1<<i for i in ids)
        if E in visited: continue
        orb=orbit(E,lambda m:(p[m] for p in perms)); visited.update(orb); wt=len(orb)
        by_size[n,"all"]+=wt
        L={m&E for m in lines if (m&E).bit_count()>=2}
        T=sorted({m&E for m in topes})
        @lru_cache(None)
        def lattice(canonical_B): return join_failure(T,canonical_B,E) is None
        found=False
        for h in ids:
            ps=list(partitions(E,h,L))
            if not ps: continue
            found=True; hb=1<<h; pair_total+=wt; by_size[n,"pairs"]+=wt
            nparts[len(ps)]+=wt
            shapes={tuple(sorted((r.bit_count(),b.bit_count()))) for r,b in ps}
            assert len(shapes)==1
            a,b=shapes.pop(); Q=target(a,b)
            side=[m for m in T if not m&hb]
            assert len(side)==(a+1)*(b+1) and len(T)==2*len(side)
            one=[]; common=[]
            for B in side:
                hist=[0]*n
                for m in side: hist[(B^m).bit_count()]+=1
                if tuple(hist)!=Q: continue
                one.append(B)
                if lattice(min(B,B^E)): common.append(B)
            profile[len(one),len(common)]+=wt
            if not common:
                lb=[B for B in side if lattice(min(B,B^E))]
                survivors.append((ids,h,ps[0],one,lb,wt))
            elif example is None:
                example=(ids,h,tuple(tuple(bits(p)) for p in ps[0]),Q,len(T),one,common)
        if found: nice_total+=wt; by_size[n,"nice"]+=wt
print("n, subsets, nice subsets, nice (subset,singleton) pairs:")
for n in range(9,13): print(n,*(by_size[n,k] for k in ("all","nice","pairs")))
print("nice total, distinguished pairs:",nice_total,pair_total)
print("number of unordered colorings per distinguished pair:",sorted(nparts.items()))
print("(one-sided matches, matches passing joins) on h-positive side -> weighted pairs:",sorted(profile.items()))
print("example (plane IDs,h,other blocks,Q,regions,matching masks,joint masks):",example)
print("surviving representative/singletons:",len(survivors))
for row in survivors[:30]: print("survivor",row)
```
