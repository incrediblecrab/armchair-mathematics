```python
from functools import cache
from itertools import combinations
from collections import Counter
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
import sympy as sp

n = 10
chords = [(a,b) for a,b in combinations(range(n),2) if 1 < b-a < n-1]
bit = {e:1<<i for i,e in enumerate(chords)}
def edge(a,b):
    return bit.get(tuple(sorted((a,b))),0)

@cache
def triang(a,b):
    if b-a <= 1:
        return (0,)
    return tuple(x|y|edge(a,k)|edge(k,b) for k in range(a+1,b)
                 for x in triang(a,k) for y in triang(k,b))

T = sorted(triang(0,9))
assert len(T) == len(set(T)) == 1430 and all(x.bit_count()==7 for x in T)
ears = [edge((i-1)%n,(i+1)%n) for i in range(n)]
fan = [sum(edge(i,j) for j in range(n)) for i in range(n)]
assert len(set(fan)&set(T)) == 10
N = sorted(set(T)-set(fan))
tip = [sum(1<<j for j,e in enumerate(ears) if e&t) for t in N]
assert all(sum(bool(t&e) for t in N)==427 for e in ears)
print("Nonfans by ear count:",sorted(Counter(x.bit_count() for x in tip).items()),flush=True)

def triple_type(I):
    return min(tuple(sorted((s*i+b)%n for i in I)) for s in (-1,1) for b in range(n))
types = Counter(triple_type(I) for I in combinations(range(n),3)
                if all(fan[i]&fan[j] for i,j in combinations(I,2)))
for I,mult in sorted(types.items()):
    S = [t for t in T if all(t&fan[i] for i in I)]
    assert len(S)==497 and S==[t for t in T if all(not t&ears[i] for i in I)]
    used, pairs = set(), []
    for a in S:
        if a not in used:
            b = next((b for b in S if b not in used and not a&b),None)
            if b is not None:
                pairs.append((a,b))
                used.update((a,b))
                if len(pairs)==68:
                    break
    assert len(used)==136 and all(not a&b for a,b in pairs)
    print("Triple, multiplicity, pairs, last pair (hex):",I,mult,len(pairs),
          tuple(map(hex,pairs[-1])),flush=True)

def images(t):
    es = [e for e in chords if bit[e]&t]
    return {sum(edge((s*a+b)%n,(s*c+b)%n) for a,c in es)
            for s in (-1,1) for b in range(n)}

ix = {t:i for i,t in enumerate(N)}
orb = [-1]*len(N)
reps, sizes = [], []
for i,t in enumerate(N):
    if orb[i] == -1:
        im = images(t)
        for u in im:
            orb[ix[u]] = len(reps)
        reps.append(i)
        sizes.append(len(im))
r = len(reps)
print("Dihedral rows:",r,flush=True)
B = [1<<i for i in range(len(N))]
compat = [sum(b for u,b in zip(N,B) if not t&u) for t in N]
at = [sum(b for h,b in zip(tip,B) if h>>j&1) for j in range(n)]
blocks = {}
for h,b in zip(tip,B):
    blocks[h] = blocks.get(h,0)|b
eligible = [sum(bs for h,bs in blocks.items() if not h&~m and (m^h).bit_count()!=1)
            for m in range(1<<n)]
full = (1<<n)-1
witness = {}
hits = [0]
def branch(m,avail,prefix):
    if not m:
        hits[0] += 1
        col = tuple(sorted(orb[i] for i in prefix))
        # Keep all one- and two-orbit patterns, plus a reproducible sample
        # of higher-diversity patterns. Every retained column is genuine.
        if len(set(col))<=2 or hash(col)%47==0:
            witness.setdefault(col,prefix)
        return
    q = avail & eligible[m] & at[(m&-m).bit_length()-1]
    while q:
        b = q&-q
        q ^= b
        i = b.bit_length()-1
        branch(m^tip[i],avail&compat[i],prefix+(i,))

for k,i in enumerate(reps):
    tail = sum(b for j,b in enumerate(B) if orb[j]>=k)
    branch(full^tip[i],tail&compat[i],(i,))
print("Anchored completions (not modulo stabilizers), retained columns:",
      hits[0],len(witness),flush=True)

cols = sorted(witness,key=lambda c:(len(set(c)),c))
rows,ptr = [],[0]
for c in cols:
    rows.extend(c)
    ptr.append(len(rows))
A = csc_matrix((np.ones(len(rows)),rows,ptr),shape=(r,len(cols)))
A.sum_duplicates()
sol = linprog([len(set(c))-1 for c in cols],A_eq=A,b_eq=sizes,
              bounds=(0,None),method="highs-ds")
print("Sampled master:",sol.message,flush=True)
if sol.success:
    J = np.flatnonzero(sol.x>1e-8).tolist()
    M = sp.Matrix(A[:,J].toarray().astype(int).tolist())
    y,params = M.gauss_jordan_solve(sp.Matrix(sizes))
    assert params.rows==0 and min(y)>0
    d = lcm(*(int(v.q) for v in y))
    w = [int(v*d) for v in y]
    assert sum(w)==427*d
    counts = [0]*len(N)
    # Replicate each clique by all 20 group elements, including repetitions.
    for j,z in zip(J,w):
        C = [N[i] for i in witness[cols[j]]]
        assert all(not a&b for a,b in combinations(C,2))
        assert all(sum(bool(a&e) for a in C)==1 for e in ears)
        for a in C:
            im = images(a)
            for u in im:
                counts[ix[u]] += z*(20//len(im))
    assert set(counts)=={20*d}
    print("EXACT: denominator, numerator sum, supported columns, expanded coverage:",
          d,sum(w),len(J),set(counts),flush=True)
    print("Certificate: integer weight : representative seven-chord masks in hex")
    for j,z in zip(J,w):
        print(f"{z}:",*(f"{N[i]:x}" for i in witness[cols[j]]))
else:
    missing = [hex(N[reps[k]]) for k in range(r) if A.getrow(k).nnz==0]
    print("Rows absent from sampled master:",missing)
```
