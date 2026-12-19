```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from importlib.util import find_spec
from shutil import which
from hashlib import sha256
import numpy as np

print("Exact cone tools:", {p: which(p) for p in ("normaliz", "4ti2-zsolve", "zsolve", "cddexec")},
      {p: find_spec(p) is not None for p in ("PyNormaliz", "cdd", "ppl", "z3", "lrcalc")}, flush=True)

def lr(a, b, v, cap=4, witnesses=None):
    n = len(v)
    a = tuple(a) + (0,) * (n-len(a))
    b = tuple(b)
    if sum(a)+sum(b) != sum(v) or any(x>y for x,y in zip(a,v)):
        return 0
    cells = [(i,j) for i in range(n) for j in range(v[i]-1,a[i]-1,-1)]
    index = {x:k for k,x in enumerate(cells)}
    above = [index.get((i-1,j),-1) for i,j in cells]
    right = [index.get((i,j+1),-1) for i,j in cells]
    used = [0]*len(b)
    word = [0]*len(cells)
    def visit(k, limit):
        if k == len(cells):
            if witnesses is not None:
                rows = [[] for _ in v]
                for (i,j), x in zip(cells,word):
                    rows[i].append(x+1)
                witnesses.append(tuple(tuple(reversed(row)) for row in rows))
            return 1
        lo = word[above[k]]+1 if above[k] >= 0 else 0
        hi = min(cells[k][0], len(b)-1)
        if right[k] >= 0:
            hi = min(hi,word[right[k]])
        total = 0
        for x in range(lo,hi+1):
            if used[x] == b[x] or (x and used[x] == used[x-1]):
                continue
            word[k] = x
            used[x] += 1
            total += visit(k+1,limit-total)
            used[x] -= 1
            if total == limit:
                break
        return total
    return visit(0,cap)

def mask(I):
    return sum(1<<i for i in I)

def rev(x,n):
    return int(f"{x:0{n}b}"[::-1],2)

# In invariant-triple coordinates the slack for (I,J,K*) is
# A[I]+B[J]+C[K*]-r q, with 8q=|A|+|B|+|C|.
def make_horn():
    out = []
    for r in range(1,8):
        items = []
        by_size = defaultdict(list)
        for I in combinations(range(8),r):
            p = tuple(i-j for j,i in reversed(tuple(enumerate(I))))
            items.append((mask(I),p))
            by_size[sum(p)].append((mask(I),p))
        for t,(i,a) in enumerate(items):
            for j,b in items[t:]:
                for k,v in by_size[sum(a)+sum(b)]:
                    if lr(a,b,v,2) == 1:
                        h = rev(k,8)
                        out.append((i,j,h,r))
                        if i != j:
                            out.append((j,i,h,r))
    assert len(out) == 8499 and len(set(out)) == len(out)
    return np.array(sorted(out),dtype=np.int32).T.copy()

H = make_horn()
print("Horn rows by subset size:", sorted(Counter(H[3].tolist()).items()), flush=True)

def unitpart(m):
    return tuple((m>>j).bit_count() for j in range(8))

def loss(m):
    cuts = [0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(cuts,cuts[1:]))

P = [unitpart(i) for i in range(128)]
W = [sum(p) for p in P]
G = [m.bit_count() for m in range(128)]
L = [loss(m) for m in range(128)]
R = [rev(m,7) for m in range(128)]
S = np.array([[sum(p[j] for j in range(8) if u>>j&1) for u in range(256)]
              for p in P],dtype=np.int32)

def orbit(t):
    return set(permutations(t)) | set(permutations(tuple(R[i] for i in t)))

reps = []
for t in combinations_with_replacement(range(128),3):
    i,j,k = t
    if L[i]+L[j]+L[k] != 12 or not 12 <= G[i]+G[j]+G[k] <= 17:
        continue
    if t <= tuple(sorted(R[x] for x in t)):
        reps.append(t)

def parts(t):
    # Permute invariant factors, making the shortest diagram the LR content.
    j,i,k = sorted(t,key=lambda x:(W[x],x))
    q,rem = divmod(W[i]+W[j]+W[k],8)
    assert rem == 0
    return P[i],P[j],tuple(q-z for z in reversed(P[k]))

stats = Counter()
by_gaps = defaultdict(Counter)
good = []
low = []
for t in reps:
    i,j,k = t
    g = G[i]+G[j]+G[k]
    mult = len(orbit(t))
    def record(label):
        stats[label,"orbits"] += 1
        stats[label,"ordered"] += mult
        by_gaps[g][label] += 1
    record("patterns")
    q,rem = divmod(W[i]+W[j]+W[k],8)
    if rem:
        continue
    record("trace")
    sl = S[i,H[0]]+S[j,H[1]]+S[k,H[2]]-q*H[3]
    if sl.min() <= 0:
        continue
    record("strict")
    a,b,v = parts(t)
    count = lr(a,b,v)
    if count == 4:
        good.append(t)
        record("four_or_more")
    else:
        low.append((t,a,b,v,count))
        record("below_four")

print("All supported gap patterns and zero-excess degree-one generators:",
      sorted(stats.items()))
print("Orbit counts by positive gaps:", {g:dict(d) for g,d in sorted(by_gaps.items())})
print("Strict zero-excess reps with <4:", len(low), low[:10])
print("Four-certified reps SHA256 (ASCII i,j,k newline in lexicographic order):",
      sha256("".join(f"{i},{j},{k}\n" for i,j,k in good).encode()).hexdigest())
if good:
    t = good[0]
    a,b,v = parts(t)
    tables = []
    lr(a,b,v,witnesses=tables)
    print("First generator:", t, "lambda,mu,nu:", (a,b,v), "four row witnesses:", tables)
```
