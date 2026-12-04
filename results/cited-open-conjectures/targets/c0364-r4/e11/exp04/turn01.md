```python
import os, sys, tempfile, time, random
from pathlib import Path
from itertools import combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

work = Path(tempfile.mkdtemp(prefix="lrmatch-", dir=".")).resolve()
print("Workspace:", work.name, flush=True)
src = r'''
from functools import lru_cache
from collections import Counter
import numpy as np

def fibers(lam, nu, width, mu=None, cap=3):
    # Rows are visited top to bottom, each from right to left.
    n = len(lam)
    if any(not (0 <= b-a <= width) for a,b in zip(lam,nu)):
        return {}
    if mu is not None and sum(nu)-sum(lam) != sum(mu):
        return {}
    L = n-1 if mu is None else sum(a > 0 for a in mu)
    bounds = [0] + ([width]*L if mu is None else list(mu[:L]))
    stride = [0] + ([(width+1)**i for i in range(L)] if mu is None else [0]*L)
    end = n*width
    word = bytearray(end+2)
    word[end+1] = L+1
    cells = []
    heights = [sum(b >= c for b in nu) for c in range(nu[0]+1)]
    for r,(a,b) in enumerate(zip(lam,nu)):
        for t in range(b-a):
            c = b-t
            pos = r*width+t
            above = (r-1)*width + nu[r-1]-c if r and c > lam[r-1] else end
            right = pos-1 if t else end+1
            ceiling = min(r+1, L-(heights[c]-r-1))
            cells.append((pos,above,right,ceiling))
    counts = [width]+[0]*L
    out = {}
    N = len(cells)
    def visit(k,key):
        if k == N:
            s = out.get(key)
            if s is None:
                out[key] = [bytes(word[:end])]
            elif len(s) < cap:
                s.append(bytes(word[:end]) if len(s)+1 < cap else None)
            return
        pos,above,right,ceil = cells[k]
        hi = min(word[right],ceil)
        for a in range(word[above]+1,hi+1):
            if counts[a] < counts[a-1] and counts[a] < bounds[a]:
                counts[a] += 1
                word[pos] = a
                visit(k+1,key+stride[a])
                counts[a] -= 1
    visit(0,0)
    return out

@lru_cache(None)
def pts(n):
    return [(i,j) for i in range(n+1) for j in range(i,n+1)]

def hive(lam,word,width):
    n = len(lam)
    w = np.frombuffer(word,np.uint8).reshape(n,width)
    ed = np.array([lam + np.sum((w>0)&(w<=i),axis=1) for i in range(n+1)])
    h = np.pad(ed.cumsum(axis=1), ((0,0),(1,0)))
    return np.array([h[i,j] for i,j in pts(n)],dtype=np.int32)

@lru_cache(None)
def conv_index(n,k):
    idx = {p:t for t,p in enumerate(pts(n+k))}
    return np.array([idx[i+u,j+v] for i,j in pts(n) for u,v in pts(k)],np.intp)

def conv(a,n,b,k):
    h = np.full(len(pts(n+k)),-10**6,np.int32)
    np.maximum.at(h,conv_index(n,k),np.add.outer(a,b).ravel())
    return h

def valid(h,b):
    # Recover the LR array. Check content, horizontal strips, and ballot prefixes.
    lam,mu,nu = b
    n = len(lam)
    a = np.zeros((n+1,n+1),np.int32)
    for (i,j),v in zip(pts(n),h):
        a[i,j] = v
    for j in range(n):
        a[j+1:,j] = a[j,j]
    lengths = np.diff(a,axis=1)
    q = np.diff(lengths,axis=0)
    return (a[0,0] == 0 and np.array_equal(lengths[0],lam)
            and np.array_equal(lengths[-1],nu)
            and np.array_equal(q.sum(axis=1),mu) and np.all(q >= 0)
            and np.all(lengths[:-1,:-1] >= lengths[1:,1:])
            and np.all(np.pad(q[:-1].cumsum(axis=1)[:,:-1],((0,0),(1,0)))
                       >= q[1:].cumsum(axis=1)))

@lru_cache(maxsize=2048)
def repeats(rec,m):
    lam,mu,nu = (np.array(list(rec[i:i+8]),np.int32) for i in (0,8,16))
    a,b = sorted((hive(lam,rec[24:56],4),hive(lam,rec[56:88],4)),key=tuple)
    f = [a,b]
    for k in range(1,m):
        f = [conv(v,8*k,a,8) for v in f] + [conv(f[-1],8*k,b,8)]
    bd = tuple(np.repeat(p,m) for p in (lam,mu,nu))
    assert len({v.tobytes() for v in f}) == m+1 and all(valid(v,bd) for v in f)
    # Exhaustive: conjugation and coefficient-two stretching give exactly m+1.
    return f

def diffs(rows):
    x,y = (rows[:,i:i+32].reshape(-1,8,4) for i in (24,56))
    u = []
    for a in range(1,7):
        z = (((y>0)&(y<=a)).sum(2)-((x>0)&(x<=a)).sum(2)).cumsum(1)
        u.append(z[:,a:7])
    u = np.concatenate(u,axis=1).astype(np.int8)
    s = u[np.arange(len(u)),(u!=0).argmax(1)]
    assert np.all(s != 0)
    return u*np.sign(s[:,None])

def conjugate(p):
    return tuple(sum(a>=j for a in p) for j in range(1,max(p)+1))
'''
(work/"lr.py").write_text(src)
sys.path.insert(0,str(work))
from lr import fibers, repeats, diffs, conjugate

P = [tuple(reversed(a))+(0,) for a in combinations_with_replacement(range(5),7)]
random.Random(3308).shuffle(P)
keypart = {sum(a*5**i for i,a in enumerate(p)):bytes(p) for p in P}
V = sorted({tuple(a+t for a in p) for p in P for t in range(5)})
va = np.asarray(V)
start = time.monotonic()
done = 0
with (work/"records.bin").open("wb") as out:
    for l in P:
        d = va-np.asarray(l)
        for j in np.flatnonzero(((d>=0)&(d<=4)).all(axis=1)):
            v = V[j]
            for k,ws in fibers(l,v,4).items():
                if len(ws)==2:
                    out.write(bytes(l)+keypart[k]+bytes(v)+ws[0]+ws[1])
        done += 1
        if time.monotonic()-start > 165:
            break
(work/"done").write_text(str(done))
rows = np.memmap(work/"records.bin",mode="r",dtype=np.uint8).reshape(-1,88)
hist = Counter()
for k in range(0,len(rows),16000):
    u = diffs(rows[k:k+16000])
    hist.update(zip(u.min(axis=1,initial=0).tolist(),u.max(axis=1,initial=0).tolist()))
print("Complete lambda slices:",done,"of",len(P),"coefficient-two records:",len(rows),
      "oriented hive displacement (min,max):",dict(hist),flush=True)

rng = random.Random(8219)
sample = rows[rng.sample(range(len(rows)),min(12000,len(rows)))]
groups = defaultdict(list)
for r,u in zip(sample,diffs(sample)):
    groups[u.tobytes()].append(r.tobytes())
eligible = [g for g in groups.values() if len(g)>=2]
seen = set()
outcomes = Counter()
for trial in range(3000):
    x,y = rng.sample(rng.choice(eligible),2)
    b = tuple(tuple(a+c for a,c in zip(x[k:k+8],y[k:k+8])) for k in (0,8,16))
    B = tuple(map(conjugate,b))
    # Restrict this pilot to conjugate rank > 8, not untransposed rank > 8.
    if len(B[2]) <= 8 or B in seen:
        continue
    seen.add(B)
    base = fibers(b[0],b[2],8,mu=b[1],cap=4).get(0,[])
    if len(base)!=3:
        continue
    sizes = []
    for m in (2,3):
        F,G = repeats(x,m),repeats(y,m)
        sums = {(f+g).tobytes() for f in F for g in G}
        sizes.append(len(sums))
    outcomes[tuple(sizes)] += 1
    if sum(outcomes.values())==1 or sizes[0]>=7 or sizes[1]>=11:
        print("Witness/pilot x,y:",[tuple(tuple(z[k:k+8]) for k in (0,8,16)) for z in (x,y)],
              "B:",B,"base LR words (rows right to left, stride 8, 0 padding):",
              [w.hex() for w in base],"distinct sums:",sizes,flush=True)
    if sizes[0]>=7 or sizes[1]>=11 or sum(outcomes.values())>=50:
        break
print("Pilot histogram (double sums,triple sums):",dict(outcomes))
```
