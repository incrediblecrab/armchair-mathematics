```python
from functools import cache
from itertools import combinations
from collections import Counter
from math import gcd, lcm
from functools import reduce
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

n = 10
chords = [(a,b) for a,b in combinations(range(n),2) if 1 < b-a < 9]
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
fans = [sum(edge(i,j) for j in range(n)) for i in range(n)]
N = sorted(set(T)-set(fans))
assert len(T)==len(set(T))==1430 and len(N)==1420
assert all(t.bit_count()==7 for t in T)
ears = [edge((i-1)%n,(i+1)%n) for i in range(n)]
tips = [sum(1<<j for j,e in enumerate(ears) if t&e) for t in N]
assert all(sum(bool(t&e) for t in N)==427 for e in ears)

@cache
def images(t):
    es = [e for e in chords if bit[e]&t]
    return frozenset(sum(edge((s*a+b)%n,(s*c+b)%n) for a,c in es)
                     for s in (-1,1) for b in range(n))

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
B = [1<<i for i in range(len(N))]
compat = [sum(b for u,b in zip(N,B) if not t&u) for t in N]
at = [sum(b for h,b in zip(tips,B) if h>>j&1) for j in range(n)]
blocks = {}
for h,b in zip(tips,B):
    blocks[h] = blocks.get(h,0)|b
eligible = [sum(bs for h,bs in blocks.items() if not h&~m and (m^h).bit_count()!=1)
            for m in range(1<<n)]
full = (1<<n)-1
witness = {}
hits = Counter()

def branch(m,avail,prefix):
    if not m:
        col = tuple(sorted(orb[i] for i in prefix))
        hits[len(col)] += 1
        witness.setdefault(col,prefix)
        return
    q = avail & eligible[m] & at[(m&-m).bit_length()-1]
    while q:
        b = q&-q
        q ^= b
        i = b.bit_length()-1
        branch(m^tips[i],avail&compat[i],prefix+(i,))

for k,i in enumerate(reps):
    tail = sum(b for j,b in enumerate(B) if orb[j]>=k)
    branch(full^tips[i],tail&compat[i],(i,))

cols = sorted(witness,key=lambda c:(len(set(c)),c))
rows,ptr = [],[0]
for c in cols:
    rows.extend(c)
    ptr.append(len(rows))
A = csc_matrix((np.ones(len(rows),dtype=np.int64),rows,ptr),shape=(r,len(cols)))
A.sum_duplicates()
print("COMPLETE enumeration:",r,"rows;",len(cols),"distinct incidence columns;",
      "anchored hits by clique size",sorted(hits.items()),flush=True)
missing = [i for i in range(r) if A.getrow(i).nnz==0]
print("Orbits with no ear-complete clique (representative hex, size, ear tips):",
      [(f"{N[reps[i]]:x}", sizes[i], [j for j in range(n) if tips[reps[i]]>>j&1])
       for i in missing],flush=True)

if missing:
    # Certify the obstruction independently, without a symmetry reduction:
    # count every clique containing this single mask, complete or incomplete.
    i = reps[missing[0]]
    hist = Counter()
    best = [(),0]
    def extend(q,p,used):
        hist[len(p),used.bit_count()] += 1
        if used.bit_count()>best[1]:
            best[:] = [p,used.bit_count()]
        while q:
            b = q&-q
            q ^= b
            j = b.bit_length()-1
            extend(q&compat[j],p+(j,),used|tips[j])
    extend(compat[i],(i,),tips[i])
    assert best[1]<10
    print("Obstructing mask chords:",[e for e in chords if bit[e]&N[i]])
    print("All cliques through that mask: (size, tips covered):count",sorted(hist.items()))
    print("Maximum tips and attaining clique:",best[1],[f"{N[j]:x}" for j in best[0]])
else:
    sol = linprog([len(set(c))-1 for c in cols],A_eq=A,b_eq=sizes,
                  bounds=(0,None),method="highs-ds")
    print("Full master:",sol.message,flush=True)
    if sol.success:
        J = np.flatnonzero(sol.x>1e-8).tolist()
        M = sp.Matrix(A[:,J].toarray().tolist())
        y,params = M.gauss_jordan_solve(sp.Matrix(sizes))
        assert params.rows==0 and min(y)>0
        d = lcm(*(int(v.q) for v in y))
        w = [int(v*d) for v in y]
        assert sum(w)==427*d
        counts = [0]*len(N)
        for j,z in zip(J,w):
            C = [N[i] for i in witness[cols[j]]]
            assert all(not a&b for a,b in combinations(C,2))
            assert all(sum(bool(a&e) for a in C)==1 for e in ears)
            for a in C:
                im = images(a)
                for u in im:
                    counts[ix[u]] += z*(20//len(im))
        assert set(counts)=={20*d}
        print("Exact denominator, weight sum, support, expanded coverage:",
              d,sum(w),len(J),20*d)
        print("Integer weight : representative clique masks (hex)")
        for j,z in zip(J,w):
            print(f"{z}:",*(f"{N[i]:x}" for i in witness[cols[j]]))
    else:
        assert sol.status==2
        sep = linprog(-np.array(sizes),A_ub=A.T,b_ub=np.zeros(len(cols)),
                      bounds=(-1,1),method="highs-ds")
        assert sep.success
        for scale in (1,2,6,60,10**6):
            v = np.rint(sep.x*scale).astype(np.int64)
            v -= max(0,int((A.T@v).max()))
            if int(np.dot(sizes,v))>0:
                break
        g = reduce(gcd,map(int,v),0)
        v //= g
        gap = int(np.dot(sizes,v))
        high = int((A.T@v).max())
        assert gap>0 and high<=0
        print("Exact separating orbit prices: orbit-size-weighted sum",gap,
              "maximum complete clique sum",high)
        print("Representative hex : nonzero integer price",
              [(f"{N[reps[i]]:x}",int(v[i])) for i in range(r) if v[i]])
```
