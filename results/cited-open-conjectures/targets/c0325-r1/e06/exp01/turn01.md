```python
from pathlib import Path
from tempfile import mkdtemp
import json, time
from itertools import combinations

print("Local catalog candidates:", sorted(
    f.name for f in Path(".").iterdir() if f.is_file() and
    any(s in f.name.lower() for s in ("catalog", "skeleton", "turn13", "surviv", "cover"))
))
work = Path(mkdtemp(prefix="nice18_", dir="."))
print("Experiment directory:", work, flush=True)

src = r'''
from itertools import combinations
from collections import defaultdict

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def secants(n, long):
    used = set()
    for m in long:
        used.update(combinations(bits(m), 2))
    return tuple(long) + tuple((1<<i)|(1<<j) for i,j in combinations(range(n),2)
                               if (i,j) not in used)

def extensions(n, long):
    # The old secants containing the new point must be pairwise disjoint.
    lines = secants(n, long)
    def rec(start, used, chosen):
        yield tuple(sorted([m for m in long if m not in chosen] +
                           [m | (1<<n) for m in chosen]))
        for j in range(start,len(lines)):
            m = lines[j]
            if not used & m:
                yield from rec(j+1,used|m,chosen+(m,))
    yield from rec(0,0,())

def invariants(n, long, marked):
    pts = range(n)
    lines = tuple(tuple(bits(m)) for m in long)
    incident = [[] for _ in pts]
    pair = [[0]*n for _ in pts]
    for m,L in zip(long,lines):
        for i in L:
            incident[i].append(L)
            for j in L:
                if i != j:
                    pair[i][j] = m
    color = tuple(int(marked and i==n-1) for i in pts)
    while True:
        sig = tuple((color[i],tuple(sorted(tuple(sorted(color[j] for j in L))
                                           for L in incident[i]))) for i in pts)
        vals = sorted(set(sig))
        index = {x:k for k,x in enumerate(vals)}
        new = tuple(index[x] for x in sig)
        if len(set(color)) == len(vals):
            return (tuple(sorted(sig)),new,pair)
        color = new

def iso(A,B):
    ca,pa = A
    cb,pb = B
    n = len(ca)
    cand = [[j for j in range(n) if ca[i]==cb[j]] for i in range(n)]
    order = sorted(range(n),key=lambda i:(len(cand[i]),-sum(bool(m) for m in pa[i])))
    image = [-1]*n
    def rec(k,used):
        if k==n:
            return True
        i = order[k]
        for j in cand[i]:
            if (used>>j)&1:
                continue
            ok = True
            for z in range(k):
                h = order[z]
                a,b = pa[i][h],pb[j][image[h]]
                if a.bit_count()!=b.bit_count():
                    ok = False
                    break
                if a:
                    for w in range(z):
                        q=order[w]
                        if ((a>>q)^(b>>image[q]))&1:
                            ok=False
                            break
                    if not ok:
                        break
            if ok:
                image[i]=j
                if rec(k+1,used|(1<<j)):
                    return True
        return False
    return rec(0,0)

def unique(n, source, marked=False):
    buckets = defaultdict(list)
    for long in source:
        key, col, pair = invariants(n,long,marked)
        obj = col,pair
        reps = buckets[key]
        if not any(iso(obj,r) for r in reps):
            reps.append(obj)
            yield long

def skeleton(n,long):
    p = 1<<n
    par = [m^p for m in long if m&p]
    singles = ((1<<n)-1) ^ sum(par)
    par.extend(1<<i for i in bits(singles))
    finite = [m for m in secants(n,[m for m in long if not m&p])
              if not any(m&g==m for g in par)]
    return sorted(par),sorted(finite)

def admissible(n,opp,s):
    par,fin=s
    return len(fin)>=opp and all(sum((m>>i)&1 for m in fin)<=opp-2 for i in range(n))
'''
(work/"mono.py").write_text(src)
exec(src)
start = time.monotonic()
base = [()]
for n in range(2,9):
    base = list(unique(n+1,(ext for old in base for ext in extensions(n,old))))
    print("Unmarked", n+1, len(base), flush=True)
    if n+1 in (8,9):
        k=n+1
        opp=17-k
        out=[]
        for old in base:
            # Forgetting the mark recovers 'old', so different old representatives
            # never need to be compared here.
            def candidates():
                for ext in extensions(k,old):
                    if admissible(k,opp,skeleton(k,ext)):
                        yield ext
            out.extend(skeleton(k,L) for L in unique(k+1,candidates(),True))
        (work/f"s{k}.json").write_text(json.dumps(out,separators=(",",":")))
        print("Marked passing unsafety degree/count bounds:",k,len(out),
              "elapsed",round(time.monotonic()-start,1),flush=True)
```
