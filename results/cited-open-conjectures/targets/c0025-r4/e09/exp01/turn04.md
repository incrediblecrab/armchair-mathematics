```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm, prod
from pathlib import Path
import tempfile
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

def cycles(*cc):
    a = np.arange(24, dtype=np.uint8)
    for c in cc:
        for i,j in zip(c,c[1:]+c[:1]):
            a[i-1] = j-1
    return a

a = cycles(tuple(range(1,24)))
b = cycles((3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16))
c = cycles((1,24),(2,23),(3,12),(4,16),(5,18),(6,10),
           (7,20),(8,14),(9,21),(11,17),(13,22),(15,19))
ident = np.arange(24,dtype=np.uint8)
rng = np.random.default_rng(20261204)
def signature(g):
    v = set(range(24))
    lens = []
    while v:
        j = next(iter(v))
        k = 0
        while j in v:
            v.remove(j)
            j = int(g[j])
            k += 1
        lens.append(k)
    return tuple(sorted(lens))

def classify(gens,N):
    G = PermutationGroup([Permutation(g.tolist()) for g in gens])
    assert G.order()==N
    ts = G.basic_transversals
    B = np.array(G.base)
    assert 5*len(B)<=64
    W = np.array([1<<(5*i) for i in range(len(B))],dtype=np.uint64)
    def pack(x):
        return x.astype(np.uint64) @ W
    k = min(range(len(ts)+1),key=lambda j:max(prod(map(len,ts[:j])),prod(map(len,ts[j:]))))
    def expand(factors):
        cur = ident[None,:]
        for s in factors:
            reps = np.asarray([p.array_form for p in s.values()],dtype=np.uint8)
            cur = cur[:,reps].reshape(-1,24)
        return cur
    T,H = expand(ts[:k]),expand(ts[k:])
    assert len(T)*len(H)==N
    TI = np.argsort(T,axis=1).astype(np.uint8)
    HI = np.argsort(H,axis=1).astype(np.uint8)
    ih,it = np.arange(len(H))[:,None],np.arange(len(T))[:,None]
    bysig,rows = {},[]
    covered = 0
    def matches(s,x):
        j = np.minimum(np.searchsorted(s,x),len(s)-1)
        return int(np.count_nonzero(s[j]==x))
    def add(g):
        nonlocal covered
        sig = signature(g)
        x = pack(TI[it,g[T[:,B]]])
        if any(matches(s,x) for s in bysig.get(sig,())):
            return False
        orb = np.unique(pack(H[ih,g[HI[:,B]]]))
        assert len(H)%len(orb)==0
        cen = (len(H)//len(orb))*matches(orb,x)
        assert cen>0 and N%cen==0
        size = N//cen
        rows.append((g.copy(),size))
        covered += size
        assert covered<=N
        bysig.setdefault(sig,[]).append(orb)
        return True
    add(ident)
    for i in range(5000):
        if covered==N:
            break
        g = gens[i] if i<len(gens) else T[rng.integers(len(T)),H[rng.integers(len(H))]]
        if add(g):
            p = g.copy()
            for j in range(2,lcm(*signature(g))):
                p = g[p]
                add(p)
    assert covered==N,(covered,N)
    print("class exhaustion:",N,len(rows),"classes, sum",covered,flush=True)
    return rows

lo = (1<<24)-1
def mask(seq):
    return sum(1<<int(i) for i in seq)
def mask_table(g):
    t = np.zeros((3,256),dtype=np.uint32)
    for k in range(3):
        for i in range(1,256):
            bit = i&-i
            t[k,i] = int(t[k,i-bit]) | (1<<int(g[8*k+bit.bit_length()-1]))
    return t
def act(t,A):
    x = t[0,A&255] | t[1,(A>>8)&255] | t[2,A>>16]
    return np.sort(x,axis=1) if A.shape[1]>1 else x

# Two reciprocal cyclic labellings of the extended binary Golay code.
for exp in [(0,1,5,6,7,9,11),(0,2,4,5,6,10,11)]:
    poly = mask(exp)
    code = [0]
    for i in range(12):
        code += [w^(poly<<i) for w in code]
    code = [w|((w.bit_count()%2)<<23) for w in code]
    octads = sorted(w for w in code if w.bit_count()==8)
    O = np.array(octads,dtype=np.uint32)[:,None]
    if len(O)==759 and all(set(act(mask_table(g),O).ravel())==set(octads) for g in (a,b,c)):
        break
else:
    raise ArithmeticError("Golay coordinate labelling mismatch")

def subsets(k):
    return [(mask(s),) for s in combinations(range(24),k)]
tetrads = {s[0] for s in subsets(4)}
sextets = []
while tetrads:
    s = min(tetrads)
    sext = tuple(sorted([s]+[w^s for w in octads if w&s==s]))
    assert len(sext)==6 and sum(sext)==lo and set(sext)<=tetrads
    sextets.append(sext)
    tetrads.difference_update(sext)
trios = [(v,w,lo^v^w) for v,w in combinations(octads,2)
         if not (v&w) and w<(lo^v^w)]
dodpairs = [(v,lo^v) for v in code if v.bit_count()==12 and v<(lo^v)]
assert (len(sextets),len(trios),len(dodpairs))==(1771,3795,1288)
objects = {"points":subsets(1),"pairs":subsets(2),"triples":subsets(3),
           "octads":[(v,) for v in octads],"dodecad pairs":dodpairs,
           "sextets":sextets,"trios":trios}

work = Path(tempfile.mkdtemp(prefix="mathieu-",dir="."))
for name,gens,N in [("M23",[a,b],10200960),("M24",[a,b,c],244823040)]:
    rows = classify(gens,N)
    np.savez_compressed(work/(name+".npz"),gens=gens,reps=[g for g,s in rows],
                        sizes=[s for g,s in rows])
    tables = [mask_table(g) for g,s in rows]
    sizes = [s for g,s in rows]
    for label,objs in objects.items():
        A = np.array(objs,dtype=np.uint32)
        ix = {tuple(v):i for i,v in enumerate(A)}
        ps = [[ix[tuple(v)] for v in act(mask_table(g),A)] for g in gens]
        unseen = set(range(len(A)))
        while unseen:
            orb = [unseen.pop()]
            for i in orb:
                for p in ps:
                    j = p[i]
                    if j in unseen:
                        unseen.remove(j)
                        orb.append(j)
            if len(orb)==1:
                continue
            V = A[orb]
            fix = [int(np.count_nonzero(np.all(act(t,V)==V,axis=1))) for t in tables]
            assert sum(f*s for f,s in zip(fix,sizes))==N
            D = sum(s for s,f in zip(sizes,fix) if f==0)
            margin = 325*D-89*N
            print(name,label,len(orb),"D",D,"delta",Fraction(D,N),"margin",margin,flush=True)
            if margin<=0:
                print("missed classes:",[(signature(g),s) for (g,s),f in zip(rows,fix) if not f])
print("reusable class representatives:",work.name)
```
