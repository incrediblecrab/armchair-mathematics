```python
from itertools import combinations, permutations, product
from math import comb
from collections import Counter

# Recheck the small-order exclusions at the minimum deficit D. Increasing D
# only decreases lambda, the set of allowable exchanges, and the repair budget.
P = {(a,b) for a,b in combinations(range(6),2) if b-a > 1}
hit = [max(sum(bool(set(e) & set(T)) for e in P)
           for T in combinations(range(6),min(p,6))) for p in range(10)]
for m in range(10,15):
    d,o = m-4,m-6
    D = comb(m,2)-m+m//10+1
    lam = o*d+11-D
    ps = [p for p in range(1,o+1)
          if p*(d-p) <= hit[p]+1+lam
          and (o-p)*d+p*p+22-D >=
              min(10+(comb(i-1,2) if i>=3 else 0)-(d-p)*i
                  for i in range(min(p,6)+1))]
    r = min(3,max(ps,default=0)) if m==14 else max(ps,default=0)
    a = d-5-r
    triples = [(U,h,j) for U in range(lam+1)
               for h in range(min(comb(o,2),lam-U)+1)
               for j in range(o+1)
               if j <= 2*h <= j*(j-1) and U >= max(0,a)*(o-j)
               and U+2*h >= o*a+j]
    print("m,D,lambda,allowed p:",m,D,lam,ps,
          "internal (U,h,j) using r =",r,":",triples)

# At m=14 the previous rooted relaxation leaves only cover degrees (3,3,3).
# Recompute the exact budget, without replacing h by the degree sum.
states = [(h,q,b,55-b+q+h)
          for h in range(10) for q in range(31) for b in range(46)
          if 2*b>=q and 55-b+q+h>=79]
print("m14 (h,mask incidence count,H edges,D):",states)
assert states == [(9,30,15,79)]
# Therefore every row has a full 3-mask and H-degree 3. A full mask is
# a 3-cover. All its vertices have degree 3 since there are 9 edges and
# Delta(J)<=3. Thus an isolated column would be universal in G.
# The chosen independent 3-cover is numbered 0,1,2. Other columns are
# specified by their nonempty neighborhood types 1,...,7 on that cover.
perms = list(permutations(range(3)))
def canonical(count):
    orbit = []
    for perm in perms:
        c = [0]*7
        for t in range(1,8):
            v = sum(1<<perm[j] for j in range(3) if t>>j&1)
            c[v-1] = count[t-1]
        orbit.append(tuple(c))
    return count == min(orbit)

def allocations(covers,cap,left=10,i=0):
    if i == len(covers):
        return int(left==0)
    T = covers[i]
    ans = 0
    for z in range(min(left,*(cap[v] for v in T))+1):
        for v in T: cap[v] -= z
        ans += allocations(covers,cap,left-z,i+1)
        for v in T: cap[v] += z
    return ans

counts = Counter()
for c in product(range(4),repeat=7):
    if any(sum(c[t-1] for t in range(1,8) if t>>j&1)!=3
           for j in range(3)) or not canonical(c):
        continue
    s = sum(c)
    types = [t for t in range(1,8) for _ in range(c[t-1])]
    es = {(j,3+i) for i,t in enumerate(types) for j in range(3) if t>>j&1}
    V = range(s+3)
    deg = [sum(v in e for e in es) for v in V]
    covers = [T for T in combinations(V,3)
              if all(a in T or b in T for a,b in es)]
    # For each column, its mask frequency plus its J-degree is its F-degree.
    ways = allocations(covers,[10-dv for dv in deg])
    counts[s,len(covers),ways] += 1
print("m14: (s, number of full masks available, feasible row histograms)"
      " -> rooted J shapes, modulo permutations preserving the chosen cover:")
for key,num in sorted(counts.items()):
    print(key,"->",num)
assert sum(num for (s,k,w),num in counts.items() if s>=4 and w)>0 or all(
    w==0 for (s,k,w) in counts if s>=4)
print("s>=4 histograms requiring shared-H or path testing:",
      sum(w*num for (s,k,w),num in counts.items() if s>=4))
```
