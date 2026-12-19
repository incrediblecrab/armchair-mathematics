```python
from collections import Counter
from itertools import product
from math import gcd
import numpy as np
import sympy as sp

# Audit which simple PSL(2,q) actions the preceding computations cover.
# Dickson's maximal subgroup list: Borel, torus normalizers, subfield
# subgroups, and exceptional A4/S4/A5. The Borel action has rank two.
lo, hi = 257, 4095
expected = set()
for q in range(4, hi + 1):
    fac = sp.factorint(q)
    if len(fac) != 1:
        continue
    (p, f), = fac.items()
    N = q*(q*q-1)//gcd(2,q-1)
    def admit(name, parameter, h):
        if N % h == 0 and lo <= N//h <= hi:
            expected.add((name, q, parameter))
    for sign in (-1, 1):
        admit("torus", sign, 2*(q-sign)//gcd(2,q-1))
    for e in sp.factorint(f):
        s = p**(f//e)
        admit("subfield", s, s*(s*s-1)//(1 if e==2 else gcd(2,s-1)))
    if p != 2:
        if f == 1 and p%8 in (3,5) and p%5 in (2,3):
            admit("exceptional", 3, 12)
        if f == 1 and p%8 in (1,7):
            admit("exceptional", 4, 24)
        if q%5 in (1,4) and (f==1 or (f==2 and p%5 in (2,3))):
            admit("exceptional", 5, 60)

# No q >= 4096 can introduce a non-Borel action in range: for subfield
# groups the index is at least sqrt(q)*(q+1)/2; for the other types use
# stabilizer size at most max(2*(q+1),60).
assert 64*4097//2 > hi and 4096*4095//4 > hi
primes = [23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
qsplit = primes + [25,27,32,49,64,81]
qnonsplit = primes[1:] + [25,27,32,49,64,81]
ex = [(31,4),(37,3),(41,4),(41,5),(43,3),(47,4),(59,5),(61,5),(71,5),(49,5)]
sub = [(27,3),(64,8),(81,9),(121,11),(169,13),(289,17),(361,19)]
tested = ({("torus",q,1) for q in qsplit} | {("torus",q,-1) for q in qnonsplit}
          | {("exceptional",q,m) for q,m in ex} | {("subfield",q,s) for q,s in sub})
print("Dickson parameter audit: missing",sorted(expected-tested),
      "extra",sorted(tested-expected),flush=True)
assert expected == tested
print("PSL2 parameter cases up to projective conjugacy:",dict(Counter(t[0] for t in tested)))

# Aggregate earlier printed histograms, explicitly retaining repeated labelled
# actions in the overall total. Columns: actions, singles, visited multis,
# all nonempty unions covered by pruning, unions d>=5, DR unions d>=5.
def from_rows(rows):
    return tuple(map(sum,zip(*[(1,s,m,(1<<s)-1,sh+mh,dr)
                               for s,sh,m,mh,dr in rows])))
def total(rows):
    return tuple(map(sum,zip(*rows)))
split_primes = from_rows([(s,0,0,0,0) for s in
                          (15,19,20,24,27,27,30,34,37,39,42,45,47,50,52,57)])
other_tori = (27,3+780+64+2+2,2,44528244809072613,4,0)
exceptional = from_rows([
    (26,5,10,2,0),(122,56,5155,251,0),(52,7,27,6,0),(15,2,1,0,0),
    (181,79,19550,699,0),(73,12,143,28,0),(33,4,6,1,0),(36,3,3,0,0),
    (51,5,12,2,0),(22,1,0,0,0)])
subfield = (7,97,45,4503599627372505,10,0)
psl = total([split_primes,other_tori,exceptional,subfield])
assert psl[0] == len(tested)
print("columns: labelled actions, singles, multis visited, unions covered, d>=5, DR d>=5")
print("PSL2 torus:",total([split_primes,other_tori]),"exceptional:",exceptional,
      "subfield:",subfield,"combined:",psl)
overall = total([psl,
    (10,62,2,1878,10,9), (5,27,0,219,0,0), (6,36,0,378,2,1),
    (3,164,286,1267650600228231653296516898813,44,0),
    (6,121,24,38654706938,11,0), (5,56,0,67110203,0,0),
    (4,251,1092,20769187434441541969034438703644668,204,0),
    from_rows([(9,1,0,0,0),(7,0,0,0,0),(21,3,4,1,0),(8,1,0,0,0)]),
    (7,195,0,105553116595193,6,0), (4,24,0,604,0,0),
    (2,20,0,2046,0,0), (3,38,0,67108989,0,0)])
print("all completed rank>=6 primitive screens, including overlaps:",overall,flush=True)

# Independently verify the only non-subset positive control on actual graph
# vertices. The split Cayley hexagon H(3) has as points the projective null
# trace-zero split octonions, with distinct points collinear iff xy=0.
P = np.array([z for z in product(range(3),repeat=7)
              if next((a for a in z if a),0)==1
              and (z[0]**2+sum(z[i]*z[i+3] for i in (1,2,3)))%3==0],dtype=int)
assert len(P)==364
index = {tuple(v):i for i,v in enumerate(P)}
def point(v):
    v = v%3
    return index[tuple((v*v[np.flatnonzero(v)[0]])%3)]
C,W,Z = P[:,0],P[:,1:4],P[:,4:7]
lines = set()
for i,X in enumerate(P):
    a,u,v = X[0],X[1:4],X[4:7]
    null = np.all(np.column_stack((a*C+Z@u, a*W-C[:,None]*u-np.cross(v,Z),
                                   C[:,None]*v-a*Z+np.cross(u,W), a*C+W@v))%3==0,axis=1)
    js = np.flatnonzero(null)
    assert len(js)==13 and null[i]
    for j in js[js>i]:
        lines.add(tuple(sorted((i,int(j),point(X+P[j]),point(X+2*P[j])))))
lines = sorted(lines)
assert len(lines)==364
flags = [(i,j) for j,line in enumerate(lines) for i in line]
atp,atl = [[] for _ in P],[[] for _ in lines]
for h,(i,j) in enumerate(flags):
    atp[i].append(h)
    atl[j].append(h)
nbr = np.array([sorted((set(atp[i])|set(atl[j]))-{h}) for h,(i,j) in enumerate(flags)])
assert nbr.shape==(1456,6)
ref = None
for root in range(len(nbr)):
    dist = np.full(len(nbr),-1,dtype=np.int16)
    front = np.array([root])
    dist[root] = 0
    d = 0
    while True:
        reached = np.unique(nbr[front])
        front = reached[dist[reached]<0]
        if not len(front):
            break
        d += 1
        dist[front] = d
    assert np.all(dist>=0)
    back = (dist[nbr] == dist[:,None]-1).sum(axis=1)
    fwd = (dist[nbr] == dist[:,None]+1).sum(axis=1)
    B,C0 = [],[]
    for j in range(d+1):
        b,c = fwd[dist==j],back[dist==j]
        assert b.max()==b.min() and c.max()==c.min()
        if j<d:
            B.append(int(b[0]))
        if j:
            C0.append(int(c[0]))
    arr = tuple(B),tuple(C0)
    if ref is None:
        ref = arr
    assert arr==ref
print("all-root verification: H(3) flag graph;",len(flags),"roots; array",ref,flush=True)

arrays = {"H(3) flags":ref,
          "O6":((6,5,5,4,4),(1,1,2,2,3)),
          "O7":((7,6,6,5,5,4),(1,1,2,2,3,3))}
for n,k in [(11,5),(12,5),(13,5),(13,6),(14,5),(14,6),(15,5)]:
    arrays[f"J({n},{k})"] = (tuple((k-i)*(n-k-i) for i in range(k)),
                               tuple(i*i for i in range(1,k+1)))
ratios = {}
for name,(b,c) in arrays.items():
    d,k = len(b),b[0]
    B,C = (*b,0),(0,*c)
    a = [k-i-j for i,j in zip(B,C)]
    L = sp.diag(*a)
    for i in range(d):
        L[i,i+1],L[i+1,i] = b[i],c[i]
    roots = L.charpoly().as_poly().real_roots()
    assert len(roots)==d+1 and roots[-1]==k
    theta = roots[-2]
    u = [sp.S.One,theta/k]
    for i in range(1,d):
        u.append(sp.cancel(((theta-a[i])*u[i]-C[i]*u[i-1])/B[i]))
    R = {i:sp.cancel(i*i*(1-u[1])/(1-u[i])) for i in range(d//2+1,d+1)}
    interior = max(R[i] for i in range(d//2+1,d-1))
    assert interior<R[d-1]<R[d]
    ratios[name] = interior/R[d]
    print(name,"theta1",theta,"eligible scores",tuple(R.values()))
assert len(set(arrays.values()))==overall[-1]==10
print("largest interior / better endpoint:",max(ratios.values()),
      "attained by",[k for k,v in ratios.items() if v==max(ratios.values())])
```
