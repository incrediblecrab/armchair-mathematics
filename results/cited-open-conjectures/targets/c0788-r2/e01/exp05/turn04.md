```python
from itertools import product
from math import gcd

def feasible(n, c, k, q):
    return 0 <= k <= c and (q - k*(k-1)//2) % n <= k*(c-k)

# At each exceptional (n,g) except (9,3), check a single right-side count R.
# Project allowable run counts to C_m and test each pair of normalized offsets.
for n,g,R in [(15,3,6),(15,5,5),(21,3,6),(21,7,7),
              (25,5,10),(27,3,9),(33,3,9),(39,3,9)]:
    h,m = n//2,n//g
    L = {i % m for i in range(h+1)
         if feasible(n,h,i,0) and feasible(n,h,n-R-i,-h*R)}
    J = {j % m for j in range(h+1)
         if feasible(n,h,j,0) and feasible(n,h+1,R-j,0)}
    targets = {(-b*(R//g)) % m for b in range(m)}
    covers = [{(a*i+c*j) % m for i,j in product(L,J)}
              for a,c in product(range(1,m), repeat=2) if gcd(a,c,m)==1]
    assert all(targets <= S for S in covers)
    print(f"{n=} {g=} {R=} left={sorted(L)} right={sorted(J)} "
          f"offset_pairs={len(covers)} min_covered={min(map(len,covers))}/{m}")

# At n=9 each allowed nonzero slope difference would produce a collision.
# Check a single explicit witness recipe directly on the points.
checked = blocked = 0
for u,v,t,w in product((0,3,6), repeat=4):
    if any((u+t*j)%9 == 0 or (v+w*j)%9 == 0 for j in range(4)):
        continue
    assert t == w == 0
    for b,s in product(range(9), repeat=2):
        A = {(j,0) for j in range(4)} | {(j,(u+t*j)%9) for j in range(4)}
        A |= {(4+j,(b+s*j)%9) for j in range(5)}
        A |= {(4+j,(b+v+(s+w)*j)%9) for j in range(4)}
        k = (-b * pow(v//3,-1,3)) % 3
        W = {(j,y) for j in (0,1,2) for y in (0,u)}
        W |= {(4+j,(b+s*j+(v if j < 2+k else 0))%9) for j in (2,3,4)}
        assert len(A)==17 and len(W)==9 and W<=A
        assert all(sum(axis)%9 == 0 for axis in zip(*W))
        checked += 1
        blocked += (5*b+10*s)%3 != 0
print("n=9 explicit witness verified:", checked, "tuples,", blocked, "blocked transversals")
```
