```python
from itertools import permutations, product, combinations
from collections import Counter

perms = list(permutations(range(5)))
def blue(x,y):
    return (x-y)%5 in (0,1,4)
def canon(p):
    return min(tuple(s*(x-p[0])%5 for x in p) for s in (-1,1))
orders = list(product(sorted(set(map(canon,perms))),perms))
assert len(orders)==1440

# e is a maximum clique of types. Insert x in its full ordered vertex
# set. Test only insertions with all required neighbours in the opposite
# outer layer. The dummy middle may be arbitrary, including empty.
def certs(A,B,h,v):
    out=set()
    for i in range(5):
        e={i,(i+1)%5}
        F=[x for x in A if x in e]
        H=[x for x in reversed(B) if x in e]
        for j,x in enumerate(A):
            if x in e:
                continue
            s=h*sum(y in e for y in A[:j])
            ids=(s-1,s) if s else (0,)
            if s<h+v and all(d<2*v and blue(x,H[int(d>=v)]) for d in ids):
                out.add(("low",i,x))
        for j,x in enumerate(B):
            if x in e:
                continue
            q=v*sum(y in e for y in B[j+1:])
            if q<h+v and all(d<2*h and blue(x,F[int(d>=h)]) for d in (q,q+1)):
                out.add(("high",i,x))
    return frozenset(out)

# All tests above compare ah+bv to 0 or +/-1, |a|,|b|<=2.
# All their homogeneous zero lines in the positive quadrant appear
# in this unimodular fan. In each cone the two ray contributions
# have the same weak sign for every tested linear form. Capping each
# nonnegative integral ray coefficient at 2 preserves every test.
rays=[(1,0),(2,1),(1,1),(1,2),(0,1)]
forms=[(a,b) for a,b in product(range(-2,3),repeat=2)]
reps=set()
for U,V in zip(rays,rays[1:]):
    assert U[0]*V[1]-U[1]*V[0]==1
    assert all((a*U[0]+b*U[1])*(a*V[0]+b*V[1])>=0 for a,b in forms)
    for i,j in product(range(3),repeat=2):
        h,v=i*U[0]+j*V[0],i*U[1]+j*V[1]
        if min(h,v)>0:
            reps.add((h,v))

print("width representatives:",sorted(reps),flush=True)
for h,v in sorted(reps):
    hist=Counter()
    for A,B in orders:
        c=certs(A,B,h,v)
        hist[len(c)]+=1
    print((h,v),"uncertified",hist[0],"min # insertion certificates",min(hist),
          flush=True)

# For equal-width exterior layers an inflatible shell must be joinable
# to every possible starting type of an interior AP. Check all five.
def joinable(A,B):
    ok=set()
    for x,z in combinations(A,2):
        for y,w in combinations(B[::-1],2):
            if blue(x,y) and blue(y,z) and blue(z,w):
                ok.update(c for c in range(5) if blue(w,c))
    return len(ok)
print("shell: # joinable starting types",sorted(Counter(joinable(A,B) for A,B in orders).items()))

# For an empty core inside two equal exterior layers, verify directly
# a five-vertex path in the uninflated order. Two complete zigzag pairs
# can then use h copies each and the fifth vertex stays as a singleton.
def has5(w):
    return any(blue(a,e) and blue(e,b) and blue(b,d) and blue(d,c)
               for a,b,c,d,e in combinations(w,5))
def has3(w):
    return any(blue(a,c) and blue(c,b) for a,b,c in combinations(w,3))
print("one-layer AP3 failures",sum(not has3(A) for A in perms))
print("two-layer AP5 failures",sum(not has5(A+B) for A,B in orders))
```
