```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np
from pysat.solvers import Minisat22

T = [(0,1), (0,2), (0,3), (1,4), (2,5), (3,6)]
I = (0,1,2,4,5)
row = [4 - (i in I) for i in range(7)]
col = [5 - sum(i in e for e in T) for i in range(7)]
full = (1 << 14) - 1
deletions = [sum(1 << v for v in s) for k in range(4)
             for s in combinations(range(14), k)]
assert len(deletions) == 470

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

# rect[p,q] is the 49-bit indicator of p x q in matrix coordinates.
idx = np.arange(128, dtype=np.int64)
rect = np.zeros((128,128), dtype=np.int64)
for i in range(7):
    rect |= ((idx[:,None] >> i) & 1) * (idx[None,:] << (7*i))
pop = np.array([i.bit_count() for i in range(128)])

# Exhaust all ordered shores for each three-vertex separator. Keep only
# cuts crossed by exactly one fixed heavy arc, in representative orientation.
parts = []
for s in deletions:
    if s.bit_count() != 3:
        continue
    live = full ^ s
    p = np.zeros(1, dtype=np.int64)
    for v in bits(live):
        p = np.concatenate((p, p | (1 << v)))
    q = live ^ p
    px, py, qx, qy = p & 127, p >> 7, q & 127, q >> 7
    tag = np.zeros_like(p)
    for a,(i,j) in enumerate(T):
        tag |= (((py >> i) & (qx >> j) & 1) << a)
        tag |= (((py >> j) & (qx >> i) & 1) << (6+a))
    ok = (tag > 0) & (tag < 64) & ((tag & (tag-1)) == 0)
    px, py, qx, qy, tag = (x[ok] for x in (px,py,qx,qy,tag))
    z = rect[px,qx] | rect[qy,py]
    zt = rect[qx,px] | rect[py,qy]
    ok = np.ones(len(z), dtype=bool)
    for i in range(7):
        ok &= pop[(z >> (7*i)) & 127] <= 6-row[i]
        ok &= pop[(zt >> (7*i)) & 127] <= 6-col[i]
    parts.append(tuple(x[ok] for x in (px,qy,tag,z)))
PX,QY,TAG,Z = (np.concatenate(a) for a in zip(*parts))

def exact(lits, k):
    return ([[-v for v in c] for c in combinations(lits,k+1)] +
            [list(c) for c in combinations(lits,len(lits)-k+1)])

base = []
for i in range(7):
    base += exact([1+7*i+j for j in range(7) if i != j], row[i])
    base += exact([1+7*j+i for j in range(7) if i != j], col[i])

def graph(A, pi):
    d = list(A) + [0]*7
    for i, mask in enumerate(A):
        for j in bits(mask):
            d[7+j] |= 1 << (7+i)
    for i,j in T:
        d[7+i] |= 1 << j
        d[7+j] |= 1 << i
    for i,j in zip(I,pi):
        d[i] |= 1 << (7+j)
    return d

def transpose(d):
    r = [0]*14
    for i,m in enumerate(d):
        for j in bits(m):
            r[j] |= 1 << i
    return r

def reach(d, live, root):
    seen = root
    todo = root
    while todo:
        b = todo & -todo
        todo ^= b
        new = d[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def failures(d):
    r = transpose(d)
    for s in deletions:
        live = full ^ s
        root = live & -live
        p = reach(d,live,root)
        if p != live:
            yield p,s,live^p
        else:
            q = reach(r,live,root)
            if q != live:
                yield live^q,s,q

def inspect(A,pi):
    d = graph(A,pi)
    r = transpose(d)
    assert [(a.bit_count(),b.bit_count()) for a,b in zip(d,r)] == [(4,5)]*7+[(5,4)]*7
    assert next(failures(d),None) is None
    critical, hw = 0, []
    for u in range(14):
        for v in bits(d[u]):
            h = d.copy()
            h[u] ^= 1 << v
            cut = next(failures(h),None)
            if cut is not None:
                p,s,q = cut
                assert s.bit_count() == 3
                assert [(a,b) for a in bits(p) for b in bits(d[a]&q)] == [(u,v)]
                critical += 1
                if u >= 7 and v < 7:
                    hw.append((u,v,tuple(bits(p)),tuple(bits(s))))
    assert critical == 51+len(hw)
    return critical,hw

def solve(pi):
    ok = np.ones(len(Z), dtype=bool)
    for i,j in zip(I,pi):
        ok &= ((PX >> i) & (QY >> j) & 1) == 0
    opts = [np.unique(Z[ok & (TAG == 1 << a)]).tolist() for a in range(6)]
    cnf = list(base)
    selector = list(range(50,56))
    wvar = {}
    for a, masks in enumerate(opts):
        choices = []
        for m in masks:
            if m not in wvar:
                w = 63 + len(wvar)
                wvar[m] = w
                cnf.extend([[-w,-(1+b)] for b in bits(m)])
            choices.append(wvar[m])
        cnf.append([-selector[a]] + choices)
    for t in range(1,7):
        for c in combinations(selector,7-t):
            cnf.append([-(56+t),*c])
    learned = 0
    with Minisat22(bootstrap_with=cnf) as sat:
        for t in range(6,-1,-1):
            while sat.solve(assumptions=[56+t] if t else []):
                pos = set(v for v in sat.get_model() if v > 0)
                A = tuple(sum(1 << j for j in range(7)
                              if i != j and 1+7*i+j in pos) for i in range(7))
                missing = set()
                for p,s,q in failures(graph(A,pi)):
                    m = int(rect[p&127,q&127] | rect[q>>7,p>>7])
                    missing.add(m)
                if not missing:
                    return t,A,learned
                for m in sorted(missing):
                    sat.add_clause([1+b for b in bits(m)])
                learned += len(missing)
    return -1,None,learned

pis = [p for p in permutations(I) if all(p[I.index(j)] == i for i,j in zip(I,p))]
assert len(pis) == 26
hist, best = Counter(), -1
for pi in pis:
    t,A,learned = solve(pi)
    hist[t] += 1
    print("pi",pi,"max_representatives",t,"connectivity_clauses",learned,flush=True)
    if t > best:
        critical,hw = inspect(A,pi)
        assert len(hw) == 2*t
        best = t
        print("BEST pi,A,critical,total,heavy(P,S); X=0..6,Y=7..13:",
              pi,A,critical,63,hw,flush=True)
print("histogram(max_representatives:involutions)",sorted(hist.items()))
```
