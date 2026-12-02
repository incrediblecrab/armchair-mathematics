```python
from functools import cache
from itertools import combinations
from collections import Counter
from math import lcm
from fractions import Fraction
import base64, zlib
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

chords = [p for p in combinations(range(10),2) if 1<p[1]-p[0]<9]
bit = {e:1<<i for i,e in enumerate(chords)}
def edge(i,j):
    return bit.get(tuple(sorted((i,j))),0)

@cache
def tri(a,b):
    if b-a<=1:
        return (0,)
    return tuple(x|y|edge(a,k)|edge(k,b) for k in range(a+1,b)
                 for x in tri(a,k) for y in tri(k,b))
T = sorted(tri(0,9))
F = [sum(edge(i,j) for j in range(10)) for i in range(10)]
N = sorted(set(T)-set(F))
assert len(T)==len(set(T))==1430 and len(N)==1420 and all(t.bit_count()==7 for t in T)
ears = [edge((i-1)%10,(i+1)%10) for i in range(10)]
G = [(s,b) for s in (-1,1) for b in range(10)]
@cache
def orbit(t):
    es = [e for e in chords if t&bit[e]]
    return frozenset(sum(edge((s*i+b)%10,(s*j+b)%10) for i,j in es) for s,b in G)
O = sorted({orbit(t) for t in N},key=min)
index = {t:i for i,t in enumerate(N)}
o = {t:k for k,U in enumerate(O) for t in U}
sizes = np.array(list(map(len,O)),dtype=int)
B = [1<<i for i in range(len(N))]
adj = [sum(b for u,b in zip(N,B) if not t&u) for t in N]
witness = {}
def rec(q,p,ids):
    witness.setdefault(tuple(sorted(ids)),p)
    while q:
        b = q&-q
        q ^= b
        j = b.bit_length()-1
        rec(q&adj[j],p+(N[j],),ids+(o[N[j]],))
for k,U in enumerate(O):
    t = min(U)
    tail = sum(b for u,b in zip(N,B) if o[u]>=k)
    rec(tail&adj[index[t]],(t,),(k,))
cols = sorted(witness)
def matrix(C,rows):
    idx = np.array([i for c in C for i in c],dtype=np.int32)
    ptr = np.r_[0,np.cumsum(list(map(len,C)),dtype=np.int32)]
    A = csc_matrix((np.ones(len(idx),dtype=np.int32),idx,ptr),shape=(rows,len(C)))
    A.sum_duplicates()
    return A
A = matrix(cols,len(O))
assert A.shape==(81,54010)

def ear_type(t):
    E = [i for i in range(10) if t&ears[i]]
    if len(E)==2:
        a,b = E
        return (2,min(b-a,10+a-b))
    return (len(E),0)
print("Ear types:",sorted(Counter(map(ear_type,N)).items()))
prices = {(2,3):2,(2,4):1,(2,5):1,(3,0):2,(4,0):2,(5,0):3}
z = np.array([prices[ear_type(min(U))] for U in O],dtype=np.int64)
score = A.T@z
print("Ear-type dual: total numerator",int(sizes@z),"peak clique price",int(score.max()),
      "histogram",sorted(Counter(map(int,score)).items()),flush=True)
if score.max()!=6:
    dual = linprog(-sizes,A_ub=A.T,b_ub=np.ones(len(cols)),bounds=(0,None),method="highs-ds")
    assert dual.success
    z = np.rint(6*dual.x).astype(np.int64)
    score = A.T@z
    print("Solver prices within ear types:",
          sorted(Counter((ear_type(min(U)),int(p)) for U,p in zip(O,z)).items()))
assert score.max()==6 and int(sizes@z)==2600
print("Exact unrestricted nonfan cover lower bound:",Fraction(int(sizes@z),6),flush=True)

# For each case, construct a cover attaining the dual using only tight
# columns. Prefer orbit-homogeneous cliques to keep certificates simple.
for absent in (False,True):
    k0 = o[0xfe]
    keep = [k for k in range(len(O)) if not absent or k!=k0]
    J = np.array([j for j,c in enumerate(cols) if score[j]==6 and (not absent or k0 not in c)])
    v = sizes[keep]
    M = A[keep,:][:,J]
    assert int(v@z[keep])==(2560 if absent else 2600)
    cost = np.array([(len(set(cols[j]))-1)**2 for j in J],dtype=float)
    sol = linprog(cost,A_eq=M,b_eq=v,bounds=(0,None),method="highs-ds")
    assert sol.success,sol.message
    jj = np.flatnonzero(sol.x>1e-8)
    mat = sp.Matrix(M[:,jj].toarray().tolist())
    y,param = mat.gauss_jordan_solve(sp.Matrix(v.tolist()))
    assert not param.rows and min(y)>0
    d = lcm(*(int(a.q) for a in y))
    weights = [int(a*d) for a in y]
    entries = [(w,tuple(sorted(witness[cols[J[i]]]))) for i,w in zip(jj,weights)]
    coverage = Counter()
    for w,C in entries:
        assert all(not a&b for a,b in combinations(C,2))
        for t in C:
            for u in orbit(t):
                coverage[u] += (20//len(orbit(t)))*w
    survivors = set(N)-(O[k0] if absent else set())
    assert set(coverage)==survivors and set(coverage.values())=={20*d}
    value = Fraction(sum(weights),d)
    assert value==Fraction(int(v@z[keep]),6)
    print("EXACT",("0xfe orbit absent" if absent else "all nonfans"),
          "cover optimum",value,"orbit denominator",d,"supported cliques",len(entries),
          "sum of integer weights",sum(weights),"expanded vertex coverage",20*d,flush=True)
    if absent:
        # Compact lossless representation. Each entry is (weight, clique size,
        # absolute indices in sorted T); unsigned base-128 little-endian varints.
        raw = bytearray()
        def put(x):
            while x>=128:
                raw.append(128+(x&127))
                x >>= 7
            raw.append(x)
        put(d)
        put(len(entries))
        ti = {t:i for i,t in enumerate(T)}
        for w,C in entries:
            put(w)
            put(len(C))
            for t in C:
                put(ti[t])
        enc = base64.b64encode(zlib.compress(bytes(raw),9)).decode()
        assert zlib.decompress(base64.b64decode(enc))==raw
        print("ABSENCE CERTIFICATE (zlib, base64):",enc,flush=True)
```
