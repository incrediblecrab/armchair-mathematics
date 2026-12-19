```python
from functools import cache
from itertools import combinations, zip_longest
from collections import Counter

# Independent geometric check of the subdivision used in the all-sizes test:
# generate rhombi by adjacency only, and test the linear map on every basis vector.
def mesh(n):
    v = tuple((r,j) for r in range(n+1) for j in range(r+1))
    def adjacent(a,b):
        x,y = a[0]-b[0], a[1]-b[1]
        return x*x-x*y+y*y == 1
    near = {a:{b for b in v if adjacent(a,b)} for a in v}
    rh = {}
    for a,b in combinations(v,2):
        if b not in near[a]: continue
        across = sorted(near[a] & near[b])
        if len(across)==2: rh[a,b] = tuple(across)
    return v,rh

v,r = mesh(5)
vv,rr = mesh(10)
halves = {}
for a,b in r:
    A,B = tuple(2*k for k in a),tuple(2*k for k in b)
    mid = tuple(x+y for x,y in zip(a,b))
    for p,q in ((A,mid),(mid,B)):
        halves[tuple(sorted((p,q)))] = (a,b)
assert (len(r),len(rr),len(halves)) == (30,135,60)
for p in v:
    H = {q:int(q==p) for q in v}
    T = {(i,j):H[i//2,j//2]+H[(i+1)//2,(j+1)//2] for i,j in vv}
    sh = {ab:H[ab[0]]+H[ab[1]]-H[c]-H[d] for ab,(c,d) in r.items()}
    for ab,(c,d) in rr.items():
        assert T[ab[0]]+T[ab[1]]-T[c]-T[d] == (sh[halves[ab]] if ab in halves else 0)
print("Subdivision identity verified on all 21 basis heights: 60 copied, 75 zero fine slacks.")

def ray(b,u,t):
    return tuple(tuple(x+t*y for x,y in zip_longest(p,q,fillvalue=0))
                 for p,q in zip(b,u))
def conj(h):
    return tuple(tuple(sum(v>=j for v in p) for j in range(1,max(p,default=0)+1)) for p in h)
def stretch(h,m):
    return tuple(tuple(m*x for x in p) for p in h)
def repeat(h,m):
    return tuple(tuple(x for x in p for _ in range(m)) for p in h)

def tableaux(h):
    a,b,c = h
    if sum(a)<sum(b): a,b=b,a
    assert sum(a)+sum(b)==sum(c)
    if any(len(p)>len(c) or any(x>y for x,y in zip(p,c)) for p in (a,b)): return 0
    a = a+(0,)*(len(c)-len(a))
    cells = [(r,j) for r in range(len(c)) for j in range(c[r]-1,a[r]-1,-1)]
    idx = {p:i for i,p in enumerate(cells)}
    nb = [(idx.get((r-1,j),-1),idx.get((r,j+1),-1)) for r,j in cells]
    word = [0]*len(cells)
    used = [0]*len(b)
    def visit(i):
        if i==len(cells): return 1
        up,rt=nb[i]
        ans=0
        for x in range(1+word[up] if up>=0 else 0,1+(word[rt] if rt>=0 else len(b)-1)):
            if used[x]==b[x] or (x and used[x-1]==used[x]): continue
            used[x]+=1
            word[i]=x
            ans+=visit(i+1)
            used[x]-=1
        return ans
    return visit(0)

b=((4,2),(3,2,1,1),(6,3,2,1,1))
for u in [((2,),(8,),(10,)),((4,),(6,),(9,1))]:
    assert tableaux(b)==3 and tableaux(u)==1
    print("seed",b,"direction",u,flush=True)
    for t in (0,1,2,3):
        h=ray(b,u,t)
        X=conj(h)
        counts=tuple(tableaux(stretch(X,m)) for m in (1,2))
        assert counts==tuple(tableaux(repeat(h,m)) for m in (1,2))
        print(" t",t,"X" if t==1 else "",X if t==1 else "",
              "exact direct tableau counts",counts,flush=True)
```
