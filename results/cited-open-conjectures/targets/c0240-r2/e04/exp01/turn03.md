```python
import base64, zlib, struct, time
from collections import Counter
import numpy as np

start = time.monotonic()
n, U = 29, (1 << 29)-1
pc = np.array([i.bit_count() for i in range(32768)], dtype=np.uint8)
def pop(x):
    return pc[x & 32767] + pc[x >> 15]
def rot(x,t):
    return ((x << t) & U) | (x >> (29-t))
def table(vals, intersect=False):
    a = np.full(1 << len(vals), U if intersect else 0, dtype=np.uint32)
    for i,v in enumerate(vals):
        h = 1 << i
        a[h:2*h] = a[:h] & v if intersect else a[:h] + v
    return a
def emit(name, rows, fmt):
    blob = b''.join(struct.pack(fmt,*row) for row in rows)
    enc = base64.b85encode(zlib.compress(blob,9)).decode()
    print(name,len(rows),fmt,enc,flush=True)

lo, hi = table(range(14)) % 29, table(range(14,29)) % 29
maps = [(table([1 << (a*i%29) for i in range(14)]),
         table([1 << (a*i%29) for i in range(14,29)])) for a in range(2,29)]
parts = []
for s in range(29):
    l = np.flatnonzero(lo == s).astype(np.uint32)
    h = np.flatnonzero(hi == (-s)%29).astype(np.uint32)
    x = (l[:,None] | (h[None,:] << 14)).ravel()
    c = pop(x)
    x = x[(c >= 10) & (c <= 25)]
    for ml,mh in maps:
        x = x[x <= (ml[x & 16383] | mh[x >> 14])]
    parts.append(x)
reps = np.concatenate(parts)
sizes = pop(reps)
import math
choose = np.array([[math.comb(j,k) if k <= j else 0 for k in range(30)]
                   for j in range(30)],dtype=np.int64)
def chunks(m):
    pts = [i for i in range(29) if m >> i & 1]
    vals = [sum(1 << ((i-j)%29) for j in pts) for i in pts]
    a,b = table(vals[:len(vals)//2],True),table(vals[len(vals)//2:],True)
    h = max(1,(1<<18)//len(b))
    for j in range(0,len(a),h):
        yield (a[j:j+h,None] & b).ravel()

cases = []
for c in range(10,26):
    x = reps[sizes == c]
    ov = np.column_stack([pop(x & rot(x,t)) for t in range(1,15)])
    moment = 2*np.left_shift(np.int64(1),ov.astype(np.int64)).sum(axis=1)
    keep = 3*moment > 2*(1 << c)
    y, ov = x[keep], ov[keep]
    prof,inv = np.unique(np.sort(ov,axis=1),axis=0,return_inverse=True)
    for i,p in enumerate(prof):
        mk = 2*choose[p,:c+1].sum(axis=0)
        rs = []
        for r in range(3,c+1):
            t = np.minimum(choose[c,:c+1],mk//(r-1))
            if np.minimum(np.minimum(r*t,29*t//r),choose[29,:c+1]).sum() > 1<<c:
                rs.append(r)
        if not rs:
            continue
        for m in y[inv == i].tolist():
            hist = sum(np.bincount(pop(z),minlength=30) for z in chunks(m))
            T = hist[::-1].cumsum()[::-1]
            ranks = sum(1<<r for r in rs if hist[r] and min(r*T[r],29*T[r]//r)>1<<c)
            if ranks:
                cases.append((c,m,ranks))
cases.sort()
assert len(cases) == 248, Counter(c for c,m,b in cases) if len(cases)!=248 else None
emit("CASES",cases,"<BII")

def subs(q):
    while q:
        yield q
        q = (q-1)&q
def normalize(s):
    return rot(s,(1-(s&-s).bit_length())%29)
def anchor_scan(c,m,ranks):
    maxr = ranks.bit_length()-1
    w = Counter()
    for z in chunks(m):
        k,v = np.unique(z[pop(z)<=maxr],return_counts=True)
        w.update(dict(zip(k.tolist(),v.tolist())))
    bysize = [[] for _ in range(maxr+1)]
    for q,v in w.items():
        bysize[q.bit_count()].append((q,v))
    wins = [rot(m,t) for t in range(29)]
    excluded = Counter()
    res, tested, mx = [], 0, {}
    for r in range(1,maxr+1):
        if ranks>>r&1:
            cache = {}
            def eligible(q):
                s = normalize(q)
                if s not in cache:
                    J = U
                    u = s
                    while u:
                        bit = u&-u
                        J &= wins[bit.bit_length()-1]
                        u ^= bit
                    cache[s] = (1<<J.bit_count())-excluded[s]
                return cache[s]
            nr = 0
            for q,v in bysize[r]:
                if any(rot(q,i)<q for i in range(1,29)):
                    continue
                ub = sum((1 if s.bit_count()&1 else -1)*eligible(s) for s in subs(q))
                assert v <= ub <= r*eligible(1)
                nr += 1
                mx[r] = max(mx.get(r,0),ub)
                if ub > 1<<c:
                    res.append((c,m,r,q,ub))
            assert nr*r == len(bysize[r])
            tested += nr
        if r < maxr:
            for q,v in bysize[r]:
                excluded[1] += v
                for s in subs(q^1):
                    excluded[s|1] += v
    return res,tested,mx

rows = []
idx = 0
while idx < len(cases):
    c = cases[idx][0]
    tested = alive = have = processed = 0
    mx = {}
    while idx<len(cases) and cases[idx][0]==c and time.monotonic()-start<248:
        _,m,ranks = cases[idx]
        a,k,d = anchor_scan(c,m,ranks)
        rows.extend(a)
        tested += k
        alive += len(a)
        have += bool(a)
        processed += 1
        for r,v in d.items():
            mx[r] = max(mx.get(r,0),v)
        idx += 1
    print("c, processed classes, tested anchors, residual anchors/classes, max UB:",c,processed,tested,alive,have,mx,flush=True)
    if time.monotonic()-start>=248:
        break
print("processed prefix",idx,"of",len(cases),"residual anchors",len(rows),"first",rows[:12],flush=True)
if len(rows)<=500:
    emit("ANCHORS",rows,"<BIBII")
else:
    emit("RESIDUAL_CLASSES",sorted(set((c,m) for c,m,r,q,v in rows)),"<BI")
```
