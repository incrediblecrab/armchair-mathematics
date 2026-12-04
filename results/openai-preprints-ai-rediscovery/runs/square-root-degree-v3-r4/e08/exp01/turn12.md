```python
import itertools, math
from fractions import Fraction
import numpy as np
import networkx as nx

# Strengthen the seven-vertex, degree-nine model using prime-order
# symmetries before the orbit subset-sum and shell-interpolation steps.
v, d = 7, 9
E = list(itertools.combinations(range(v), 2))
idx = {e:i for i,e in enumerate(E)}
m = len(E)
def edge_perm(p):
    return [idx[tuple(sorted((p[i],p[j])))] for i,j in E]
P = np.array([[1 << i for i in edge_perm(p)]
              for p in itertools.permutations(range(v))], dtype=np.int32)
orb = np.full(1 << m, -1, dtype=np.int16)
reps = []
for g in nx.graph_atlas_g():
    if len(g) != v: continue
    ids = [idx[tuple(sorted(e))] for e in g.edges()]
    images = np.bitwise_or.reduce(P[:,ids], axis=1, initial=0)
    assert np.all(orb[images] == -1)
    orb[images] = len(reps)
    reps.append(sum(1 << i for i in ids))
assert min(orb) >= 0
size = np.bincount(orb)
comp = (1 << m)-1
forced = {int(orb[0]),int(orb[comp])}
for prime in (7,5):
    ep = edge_perm(tuple((i+1)%prime if i<prime else i for i in range(v)))
    unseen = set(range(m))
    blocks = []
    while unseen:
        j = next(iter(unseen))
        B = 0
        while j in unseen:
            unseen.remove(j); B |= 1 << j; j = ep[j]
        blocks.append(B)
    long = [b for b in blocks if b.bit_count()==prime]
    short = [b for b in blocks if b.bit_count()==1]
    assert len(long)+len(short)==len(blocks)
    # On a fixed short-bit assignment, the indicator restricted to the
    # long orbit bits has F_p degree <=1. Indeed, expand its integral
    # multilinear polynomial in the ORIGINAL edge bits. Non-invariant
    # monomials come in p-tuples and cancel mod p. A surviving monomial
    # contains at most one long orbit, since 2p>d. An affine Boolean
    # function mod p, p odd, is constant or depends on a single bit.
    # Check that every candidate dictator is ruled out by graph isomorphism.
    for svec in itertools.product((0,1), repeat=len(short)):
        S = sum(x*b for x,b in zip(svec,short))
        assignments = list(itertools.product((0,1),repeat=len(long)))
        J = [int(orb[S+sum(x*b for x,b in zip(a,long))]) for a in assignments]
        for j in range(len(long)):
            assert any(r==s and a[j]!=b[j] for r,a in zip(J,assignments)
                       for s,b in zip(J,assignments))
        # Hence each such face is monochromatic. The 7-face equates
        # empty and complete, and both 5-faces meet one of these.
        assert forced.intersection(J)
        forced.update(J)
    print("prime, fixed orbit lengths, total classes forced to empty value:",
          prime,list(map(int.bit_count,blocks)),len(forced))

# Normalize the empty graph's indicator to 0; recover both output
# orientations by maximizing |L|. Also use a conditional congruence:
# for every k-set G, the sum of z over all supergraphs of G is divisible
# by 2^(m-k-d) when k<m-d. Summing over the orbit of G expresses this
# constraint using the higher orbit counts. First impose the cheaper
# aggregate version separately on k fixed present and l fixed absent
# edges, summing over all such conditions.
C = [math.comb(m,k) for k in range(m+1)]
allowed = []
valid = []
for k in range(m+1):
    a = {0}
    for i,r in enumerate(reps):
        if r.bit_count()==k and i not in forced:
            a.update([x+int(size[i]) for x in a])
    allowed.append(sorted(a))
    table = np.zeros(C[k]+1,dtype=bool)
    table[list(a)] = True
    valid.append(table)
nodes = list(range(5))+list(range(17,22))
def entry(k,j):
    t = Fraction(C[k],C[j])*math.prod(Fraction(k-i,j-i) for i in nodes if i!=j)
    assert t.denominator==1
    return int(t)
T = np.array([[entry(k,j) for j in nodes] for k in range(m+1)],dtype=np.int64)
def prod(js):
    return np.array(list(itertools.product(*[allowed[j] for j in js])),dtype=np.int64)
U = prod(nodes[:5])@T[:,:5].T
V = prod(nodes[5:])@T[:,5:].T
ks = list(range(5,17))
def ranges(k):
    z = np.sort(V[:,k])
    return np.searchsorted(z,-U[:,k]),np.searchsorted(z,C[k]-U[:,k],side="right")
k = min(ks,key=lambda k: np.subtract(*ranges(k)[::-1]).sum())
lo,hi = ranges(k)
V = V[np.argsort(V[:,k])]
profiles = []
for i in range(len(U)):
    js = np.arange(lo[i],hi[i])
    for j in ks:
        if not len(js): break
        t = U[i,j]+V[js,j]
        ok = (0<=t)&(t<=C[j])
        js = js[ok][valid[j][t[ok]]]
    if len(js): profiles.extend(U[i]+V[js])
profiles = np.array(profiles)
print("remaining shell profiles, orientation normalized:",len(profiles))
def choose(a,b):
    return math.comb(a,b) if b<=a else 0
for kl in range(m-d):
    for k in range(kl+1):
        l = kl-k
        a = np.array([choose(j,k)*choose(m-j,l) for j in range(m+1)])
        profiles = profiles[(profiles@a)%(1<<(m-kl-d))==0]
N = abs(2*(profiles@np.arange(m+1,-m,-2))-(1<<m))
print("after aggregate conditional congruences:",len(N),
      "above 1:",int((N>(1<<m)).sum()),"maximum |L|:",Fraction(int(N.max()),1<<m))
print("maximizing profile:",profiles[N.argmax()].tolist())
```
