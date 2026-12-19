```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from random import Random
import numpy as np

def digits(g, d):
    return tuple((g >> (2*j)) & 3 for j in range(d))

def count_layer(gs, t, d):
    dp = np.zeros((t+1,) + (4,)*d, dtype=np.int64)
    dp[(0,)*(d+1)] = 1
    for i, g in enumerate(gs):
        k = min(i+1, t)
        dp[1:k+1] += np.roll(dp[:k], digits(g,d), axis=tuple(range(1,d+1)))
    assert int(dp[t].sum()) == comb(len(gs), t)
    return dp[t]

def pack(coords):
    return sum(int(a % 4) << (2*j) for j,a in enumerate(coords))

raw = [0,9,26,35,44,53,62,23,8,1,34,27,52,45,22,63]
graphs = [pack([(s >> j) & 1 for j in range(6)]) for s in raw for _ in range(3)]
ALL = (1 << 4096)-1

@lru_cache(None)
def ops(g):
    out = []
    for j,a in enumerate(digits(g,6)):
        if a:
            z = 4**j
            lo = ((1 << ((4-a)*z))-1)*(ALL//((1 << (4*z))-1))
            out.append((lo, ALL ^ lo, a*z, (4-a)*z))
    return out

def shift(bits, op):
    for lo,hi,f,b in op:
        bits = ((bits & lo) << f) | ((bits & hi) >> b)
    return bits

def hsum(indices):
    return pack(map(sum,zip(*(digits(graphs[i],6) for i in indices))))

def pick14(indices, goal):
    hist = [[1]+[0]*14]
    for pos,u in enumerate(indices,1):
        p = hist[-1]
        q = p.copy()
        for k in range(min(14,pos),0,-1):
            q[k] |= shift(p[k-1],ops(graphs[u]))
        hist.append(q)
        if not (q[14] >> goal) & 1:
            continue
        selected = []
        k, g = 14, goal
        for z in range(pos,0,-1):
            if (hist[z-1][k] >> g) & 1:
                continue
            i = indices[z-1]
            selected.append(i)
            g = pack([a-b for a,b in zip(digits(g,6), digits(graphs[i],6))])
            k -= 1
        assert k == g == 0 and hsum(selected) == goal
        return set(selected)

# A short contradiction: three disjoint 14-sets of the same horizontal
# 2-torsion sum, avoiding the marks. Their three pairwise unions give 0=1.
rng = Random(1128)
success, attempts, failed = [], Counter(), []
for triple in combinations(range(16),3):
    body = [i for i in range(48) if i//3 not in triple or i%3==2]
    goal = hsum(body)
    assert len(body) == 42 and all(a%2==0 for a in digits(goal,6))
    for try_no in range(1,17):
        if try_no > 1:
            rng.shuffle(body)
        A = pick14(body,goal)
        if A is None:
            continue
        B = pick14([i for i in body if i not in A],goal)
        if B is None:
            continue
        C = set(body) - (A|B)
        assert not A&B and len(C)==14 and hsum(C)==goal
        if not success:
            print("graph example: double omissions at sites",triple,"target",digits(goal,6),
                  "three index masks", [hex(sum(1<<i for i in D)) for D in (A,B,C)])
        success.append(triple)
        attempts[try_no] += 1
        break
    else:
        failed.append(triple)
covered = set(ab for triple in success for ab in combinations(triple,2))
print("graph omission triples with short certificate:",len(success),"/ 560, attempts",
      sorted(attempts.items()),"distinct site-pairs covered",len(covered),"/ 120")
print("graph full N28, singleton zero, marks 0,1 at heights 1,3; all others 0:",
      int(count_layer([g+4096*({0:1,1:3}.get(i,0)) for i,g in enumerate(graphs+[0])],28,7).flat[0]))

# Quantify the doubled-seed obstruction. After a horizontal change of basis
# its sites are a product of two tetrahedra {0,e1,e2,e3}.
def vert(a,j):
    return 0 if not a else 4**(3*j+a-1)
seed = [vert(s%4,0)+vert(s//4,1) for s in range(16) for _ in range(2)]

def add(piv,v):
    while v:
        p = v.bit_length()-1
        if p not in piv:
            piv[p] = v
            return
        v ^= piv[p]

def min_even_subsets(n,j):
    return min(sum(comb(b,x)*comb(n-b,j-x) for x in range(0,j+1,2))
               for b in range(n+1))

for marks in [(0,1),(0,2),(0,10)]:
    U = [i for i in range(32) if i not in marks]
    at = [[i for i in U if i//2==s] for s in range(16)]
    aff = [sum(1<<i for i in U)]
    aff += [sum(1<<i for i in U if (seed[i]>>(2*j)) & 1) for j in range(6)]
    basis = {}
    for w in aff:
        add(basis,w)
    assert len(basis) == 7
    switches = [(z[:1],z[1:]) for z in at if len(z)==2]
    for a,c in combinations(range(4),2):
        for b,d in combinations(range(4),2):
            ss = [a+4*b,c+4*d,a+4*d,c+4*b]
            if all(at[s] for s in ss):
                z = [at[s][0] for s in ss]
                switches.append((z[:2],z[2:]))
    weighted = []
    for left,right in switches:
        w = sum(1<<i for i in left+right)
        assert all(not ((f&w).bit_count()%2) for f in aff)
        assert (pack(map(sum,zip(*(digits(seed[i],6) for i in left)))) ==
                pack(map(sum,zip(*(digits(seed[i],6) for i in right)))))
        rest = [seed[i] for i in U if not ((w>>i)&1)]
        m = int(count_layer(rest,14-len(left),6).min())
        weighted.append((m,w))
    piv = {}
    for m,w in sorted(weighted,reverse=True):
        if m==0:
            break
        add(piv,w)
        if len(piv)==23:
            break
    assert len(piv)==23
    amin = int(count_layer([seed[i] for i in U],14,6).min())
    print("double marks",marks,"min horizontal multiplicity at 14",amin,
          "uniform switch multiplicity at rank 23",m,
          "N28 lower bounds using only 14+14 (15,16,17 unmarked additions; affine/nonaffine):",
          [(amin*min_even_subsets(n,14),m*comb(n,14)) for n in (15,16,17)])

# Explicit representative at the actual threshold, with a zero-sum 32-seed.
g49 = [g + 4096*({0:1,1:3}.get(i,0)) for i,g in enumerate(seed)] + [8192]*17
print("double full N28, same-site marks 0,1 of heights 1,3; 17 copies of (0^6,2):",
      int(count_layer(g49,28,7).flat[0]))
```
