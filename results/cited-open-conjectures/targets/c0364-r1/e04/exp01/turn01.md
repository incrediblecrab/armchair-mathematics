```python
from pathlib import Path
from tempfile import mkdtemp
from ctypes.util import find_library
from importlib.util import find_spec
import sys

work = Path(mkdtemp(prefix="ktt7_"))
print("work:", work, flush=True)
print("exact solver availability:",
      {p: bool(find_spec(p)) for p in ("z3", "islpy", "pysmt", "pysat")},
      {p: find_library(p) for p in ("z3", "isl")}, flush=True)

src = r'''
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np

def parts(g):
    s = 0
    p = [0]
    for v in reversed(g):
        s += v
        p.append(s)
    return tuple(reversed(p))

def gaps(p):
    return tuple(a-b for a,b in zip(p,p[1:]))

def lr(lam, mu, nu, cap=4, words=False):
    # Reverse row reading order: choose each letter subject to the row,
    # column, remaining-content and prefix-ballot conditions.
    n = len(nu)
    lam = tuple(lam) + (0,)*(n-len(lam))
    if sum(lam)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(lam,nu)):
        return [] if words else 0
    cells = [(i,j) for i in range(n) for j in range(nu[i]-1,lam[i]-1,-1)]
    index = {x:k for k,x in enumerate(cells)}
    top = [index.get((i-1,j),-1) for i,j in cells]
    right = [index.get((i,j+1),-1) for i,j in cells]
    used = [0]*len(mu)
    word = [0]*len(cells)
    hits = []
    count = 0
    def visit(k):
        nonlocal count
        if k==len(cells):
            count += 1
            if words: hits.append(tuple(x+1 for x in word))
            return
        lo = word[top[k]]+1 if top[k]>=0 else 0
        hi = min(cells[k][0],len(mu)-1,
                 word[right[k]] if right[k]>=0 else len(mu)-1)
        for t in range(lo,hi+1):
            if used[t]>=mu[t] or (t and used[t]>=used[t-1]): continue
            used[t] += 1
            word[k] = t
            visit(k+1)
            used[t] -= 1
            if cap is not None and count>=cap: return
    visit(0)
    return hits if words else count

def triple(gs):
    a,b,c = map(parts,gs)
    D,r = divmod(sum(a)+sum(b)+sum(c),len(a))
    if r: return None
    return a,b,tuple(D-x for x in reversed(c))

def canonical(gs):
    return min(tuple(sorted(gs)),tuple(sorted(g[::-1] for g in gs)))

def orbit(gs):
    return set(permutations(gs)) | set(permutations(g[::-1] for g in gs))

def pad(tr,n=7):
    a,b,v = (tuple(p)+(0,)*(n-len(p)) for p in tr)
    return (gaps(a),gaps(b),gaps(v)[::-1])

@lru_cache(None)
def horns(n):
    rows = []
    for r in range(1,n):
        S = list(combinations(range(n),r))
        shapes = {I:tuple(i-j for j,i in reversed(list(enumerate(I)))) for I in S}
        group = {}
        for K in S: group.setdefault(sum(shapes[K]),[]).append(K)
        def block(I):
            return tuple(n*sum(i<t for i in I)-r*t for t in range(1,n))
        for I,J in combinations_with_replacement(S,2):
            for K in group.get(sum(shapes[I])+sum(shapes[J]),()):
                if lr(shapes[I],shapes[J],shapes[K],2)!=1: continue
                C = tuple(n-1-k for k in reversed(K))
                rows.append(block(I)+block(J)+block(C))
                if I!=J: rows.append(block(J)+block(I)+block(C))
    H = np.array(sorted(set(rows)),dtype=np.int32)
    return H

def facecost(g):
    cost = run = 0
    for gap in g:
        run = run+1 if gap==0 else 0
        cost += run
    return cost

def seedbank():
    out = set()
    for n in range(4,8):
        arms = [g for g in product((0,1),repeat=n-1) if 1<=sum(g)<=3]
        for gs in combinations_with_replacement(arms,3):
            if gs!=canonical(gs): continue
            tr = triple(gs)
            if tr is None or lr(*tr,4)<4: continue
            # Padding and invariant-factor symmetry do not commute.
            for o in orbit(gs):
                tr0 = triple(o)
                if tr0 is not None and min(tr0[2])>=0:
                    out.add(canonical(pad(tr0)))
    logseed = ((2,2,1,1,0,0),(3,2,1,1,0,0),(4,3,2,2,1,1))
    assert lr(*logseed,None)==4
    out.add(canonical(pad(logseed)))
    return sorted(out, key=lambda x:(sum(map(sum,x)),x))

def full_seeds(bank):
    return sorted(set(o for s in bank for o in orbit(s)),
                  key=lambda gs:(sum(map(sum,gs)),gs))

def flat(gs):
    return sum(gs,())

def minimal_binary_faces():
    arms = [g for g in product((0,1),repeat=6) if facecost(g)<=5]
    for gs in combinations_with_replacement(arms,3):
        if gs!=canonical(gs): continue
        d = 15-sum(map(facecost,gs))
        if d>=10 and triple(gs) is not None: yield d,gs
'''
(work/"exp7.py").write_text(src)
sys.path.insert(0,str(work))
from exp7 import *
import pickle

H = horns(7)
assert all(tuple(row) in setrows for setrows in [set(map(tuple,H))]
           for row in H.reshape(-1,3,6)[:,[2,0,1],:].reshape(-1,18))
bank = seedbank()
assert all(lr(*triple(s),4)==4 for s in bank)
(work/"bank.pkl").write_bytes(pickle.dumps(bank))
print("nontrivial Horn facets:",len(H),"verified seed symmetry classes:",len(bank),
      flush=True)
print("smallest seed, LR reading words:",triple(bank[0]),
      lr(*triple(bank[0]),4,True),flush=True)

# For unit positive gaps a seed with a gap >1 cannot dominate.
seeds = [s for s in full_seeds(bank) if max(flat(s))<=1]
G = np.array([flat(s) for s in seeds],dtype=np.int16)
# 7*Horn slacks, evaluated exactly. Block the multiplication for memory.
HS = np.empty((len(seeds),len(H)),dtype=np.int16)
for k in range(0,len(G),256):
    HS[k:k+256] = G[k:k+256].astype(np.int32) @ H.T
assert np.all(HS>=0) and np.all(HS%7==0)
print("oriented binary seeds:",len(G),flush=True)
stats = Counter()
misses = []
for d,gs in minimal_binary_faces():
    stats[d,"trace"] += 1
    x = np.array(flat(gs),dtype=np.int32)
    slack = H@x
    if slack.min()<7: continue
    stats[d,"strict"] += 1
    eligible = np.flatnonzero(np.all(G<=x,axis=1))
    covered = False
    for ii in range(0,len(eligible),32):
        ix = eligible[ii:ii+32]
        if np.any(np.all(HS[ix]<=slack,axis=1)):
            covered = True
            break
    if covered:
        stats[d,"covered"] += 1
    else:
        cnt = lr(*triple(gs),4)
        stats[d,"uncovered capped LR="+str(cnt)] += 1
        misses.append((d,gs,cnt))
(work/"misses.pkl").write_bytes(pickle.dumps(misses))
print("unit-gap test (modulo permutations and simultaneous dual):")
for d in range(10,16):
    print(d,{key:num for (dim,key),num in sorted(stats.items()) if dim==d})
print("first uncovered:",[(d,triple(gs),c) for d,gs,c in misses[:3]])
```
