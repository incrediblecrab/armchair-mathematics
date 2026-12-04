```python
from itertools import permutations, combinations
from collections import Counter
import hashlib, math, random
import numpy as np

I = tuple(range(25))
def prod(p, q):
    return tuple(q[x] for x in p)
def inv(p):
    return tuple(p.index(x) for x in I)
def length(p):
    seen = set()
    d = 25
    for x in I:
        if x not in seen:
            d -= 1
            while x not in seen:
                seen.add(x)
                x = p[x]
    return d

edges = list(combinations(I, 2))
T = [tuple(y if j == x else x if j == y else j for j in I) for x,y in edges]
def add(x,y):
    return (x%5+y%5)%5 + 5*((x//5+y//5)%5)
def mul(x,y):
    return (x%5*(y%5)+2*(x//5)*(y//5))%5 + 5*((x%5*(y//5)+(x//5)*(y%5))%5)
neg = [mul(4,x) for x in I]
H = []
for x,y in edges:
    d = add(x,neg[y])
    H.append(tuple(add(mul(mul(d,d),w),mul(3,add(x,y))) for w in I))
assert len(set(H)) == 300 and all(length(h)%2 == 0 for h in H)
print("phase minimum nonidentity support", min(sum(x!=y for x,y in zip(I,h)) for h in H if h!=I))

K = (0,1,3,11,12)
G = []
for perm in permutations(K):
    a = list(I)
    for x,y in zip(K,perm):
        a[x]=y
    if length(a)%2==0:
        G.append(tuple(a))
ix = {a:i for i,a in enumerate(G)}
D = [tuple((a*(x%7)+b)%7+7*(x//7) if x<14 else x for x in I)
     for a in range(1,7) for b in range(7)]
dist = Counter(length(prod(g,d)) for g in G for d in D if d!=I)
print("between-anchor relative lengths", sorted(dist.items()))
assert min(dist)>4

# slots 60*c+j represent (packet c, group element G[j]).
# If edge t occupies slot (c,a), left-translating its center by s
# changes its phase to the seed phase occupying (c,s*a).
m = len(G)
internal = [i for i,(x,y) in enumerate(edges) if x in K and y in K]
fixed = set(internal)
t0 = T[internal[0]]
slot = [-1]*300
for t in internal:
    slot[ix[prod(T[t],t0)]] = t
rng = random.Random(250042)
free = [i for i in range(300) if slot[i]<0]
pool = [t for t in range(300) if t not in fixed]
rng.shuffle(pool)
for i,t in zip(free,pool):
    slot[i]=t
B = np.array([[prod(inv(a),t) for a in G] for t in T], dtype=np.uint8)
internal_bit = np.array([i in fixed for i in range(300)])
def badpairs(slot):
    out=[]
    for c in range(5):
        e=np.array(slot[m*c:m*(c+1)])
        b=B[e,np.arange(m)]
        bad=(np.count_nonzero(b[:,None]!=b,axis=2)<=4) & ~(internal_bit[e,None]&internal_bit[e])
        out.extend((m*c+int(i),m*c+int(j)) for i,j in zip(*np.where(np.triu(bad,1))))
    return out
def local(i,t,exclude):
    start=i//m*m
    ids=[k for k in range(start,start+m) if k!=i and k!=exclude]
    b=B[[slot[k] for k in ids],np.array(ids)%m]
    return int(np.count_nonzero(np.count_nonzero(b!=B[t,i%m],axis=1)<=4))

bad=badpairs(slot)
print("initial conflicts",len(bad))
for step in range(500):
    if not bad:
        break
    u,v=rng.choice(bad)
    can=[i for i in (u,v) if slot[i] not in fixed]
    i=rng.choice(can)
    choices=free.copy()
    rng.shuffle(choices)
    for j in choices:
        if j==i:
            continue
        if local(i,slot[j],j) or local(j,slot[i],i):
            continue
        if i//m==j//m and np.count_nonzero(B[slot[j],i%m]!=B[slot[i],j%m])<=4:
            continue
        slot[i],slot[j]=slot[j],slot[i]
        break
    else:
        j=rng.choice(free)
        slot[i],slot[j]=slot[j],slot[i]
    bad=badpairs(slot)
print("remaining conflicts",len(bad),"at iteration",step)
if not bad:
    mt=[[ix[prod(a,b)] for b in G] for a in G]
    rows={tuple(slot[c*m+mt[s][j]] for c in range(5) for j in range(m)) for s in range(m)}
    assert len(rows)==60 and all(sorted(row)==list(range(300)) for row in rows)
    # Verify coset/phase consistency without expanding 220 million products.
    assignment={}
    for s,a in enumerate(G):
        for k,t in enumerate(slot):
            r=prod(a,T[t])
            f=slot[(k//m)*m+mt[s][k%m]]
            assert assignment.setdefault(r,f)==f
    mins=[]
    for f in range(300):
        b=np.array([r for r,h in assignment.items() if h==f],dtype=np.uint8)
        d=np.count_nonzero(b[:,None]!=b,axis=2)
        mins.append(int(d[np.triu_indices(len(b),1)].min()))
    print("minimum Hamming distances by phase",sorted(Counter(mins).items()))
    assert min(mins)>4
    print("slot permutation",",".join(map(str,slot)))
    print("certified requested odd rows",len(D)*len(rows),
          "distinct centers",len(D)*len(assignment),
          "distinct odd products",300*len(D)*len(assignment),
          "required centers",math.factorial(23))
```
