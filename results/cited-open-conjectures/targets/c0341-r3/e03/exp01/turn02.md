```python
from itertools import product, combinations
from collections import Counter

# The manifest is absent. Start a topology-independent enumeration: suppress
# private degree-two paths, retaining the seven rim vertices and interior hubs.
# Between a hub and a rim vertex only lengths 1,2,3 restrict a Petersen color.
# Digit 0 means no restriction. This relaxation includes disks with longer paths.
def distances(adj):
    n = len(adj)
    R = [[{i} for i in range(n)]]
    for _ in range(7):
        R.append([set().union(*(adj[u] for u in S)) for S in R[-1]])
    return R

cycle = [{(i-1)%7, (i+1)%7} for i in range(7)]
P = [sum(1<<j for j in c) for c in combinations(range(5), 2)]
pet = [{j for j,b in enumerate(P) if not a&b} for a in P]
C, K = distances(cycle), distances(pet)
assert all(len(S)==10 for S in K[4])
laws = [(5,41,42,82,84), (9,37,42,82,84)]
pre = [[P.index(sum(1<<j for j,m in enumerate(law) if m>>i&1))
        for i in range(7)] for law in laws]

def ok(i,a,j,b):
    if not a or not b: return True
    d=(j-i)%7
    return all(z>=7 or z%2==0 for z in (a+b+d,a+b+7-d))

def domain(t,R,pre,n):
    S=set(range(n))
    for i,a in enumerate(t):
        if a: S &= R[a][pre[i]]
    return sum(1<<s for s in S)

valid = [t for t in product(range(4), repeat=7)
         if all(ok(i,t[i],j,t[j]) for i,j in combinations(range(7),2))]
print("Eligible single-spoke-per-terminal profiles:", len(valid))
for name,R,b,n in [('rim retraction',C,range(7),7),
                   ('Petersen law A',K,pre[0],10),('Petersen law B',K,pre[1],10)]:
    ds = Counter(domain(t,R,b,n) for t in valid)
    sizes = Counter()
    for m,c in ds.items(): sizes[m.bit_count()] += c
    print(name, "domain-size histogram", sorted(sizes.items()),
          "distinct domains",len(ds))
    if 0 in ds: print("example empty domain", next(t for t in valid if not domain(t,R,b,n)))

# Even allowing multiple private paths for one pair makes no difference:
# simultaneous lengths 1 and 2, 1 and 4, or 2 and 3 give a 3- or 5-cycle;
# among odd lengths the shorter is stronger. An eligible private rim-rim path
# is redundant: it is at least as long as the rim arc of the same parity.
for i,j in combinations(range(7),2):
    d=j-i
    for a in range(1,8):
        if all(z>=7 or z%2==0 for z in (a+d,a+7-d)):
            assert j in C[a][i]

# Compute closure under walks that use the rim. It gives a smaller catalogue
# for combining multiple hubs, and adds only implications of existing paths.
def close(t):
    out=[]
    for j in range(7):
        lengths={a+q for i,a in enumerate(t) if a for q in range(3)
                 if j in C[q][i] and a+q<=3}
        assert not (2 in lengths and (1 in lengths or 3 in lengths))
        out.append(min(lengths) if lengths else 0)
    return tuple(out)
types=sorted(set(map(close,valid)))
assert all(close(t)==t for t in types)
print("Closed hub types",len(types),"by number of nonzero entries",
      sorted(Counter(sum(bool(a) for a in t) for t in types).items()))
for b in pre:
    assert all(domain(t,K,b,10)==domain(close(t),K,b,10) for t in valid)
```
