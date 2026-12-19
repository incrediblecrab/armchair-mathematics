```python
from pathlib import Path
import pickle, sys, time
import numpy as np
from collections import Counter
from itertools import combinations
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

work = Path("/tmp/s16_three_centers_irqypfij")
src = r'''
from functools import lru_cache
I = tuple(range(16))
bad = {(3,), (2,2)}
@lru_cache(maxsize=16384)
def typ(p):
    seen = set()
    lens = []
    for i,j in enumerate(p):
        if i == j or i in seen: continue
        a, k = i, 0
        while a not in seen:
            seen.add(a); k += 1; a = p[a]
        lens.append(k)
    return tuple(sorted(lens,reverse=True))
@lru_cache(maxsize=16384)
def inv(p):
    q = list(I)
    for i,j in enumerate(p): q[j] = i
    return tuple(q)
def mul(p,q): return tuple(q[i] for i in p)
def swap(p,i,j):
    q = list(p); q[i],q[j] = q[j],q[i]
    return tuple(q)
@lru_cache(maxsize=32768)
def paircanon(a,b):
    # For each connected component, choose the least rooted BFS encoding.
    todo = {i for i in I if a[i]!=i or b[i]!=i}
    comps = []
    while todo:
        r = min(todo)
        def rooted(r):
            order = [r]; idx = {r:0}; out = bytearray()
            for x in order:
                for y in (a[x],b[x]):
                    j = idx.get(y)
                    if j is None:
                        j = idx[y] = len(order); order.append(y)
                    out.append(j)
            return bytes(out),order
        code, vertices = rooted(r)
        for t in vertices[1:]:
            code = min(code,rooted(t)[0])
        comps.append(code)
        todo.difference_update(vertices)
    return tuple(sorted(comps))
def moment(u,v):
    a,b = typ(u),typ(v)
    if a in bad or b in bad: return None
    if not a: return ("q",b)
    if not b or u==v: return ("q",a)
    ui = inv(u); w = mul(v,ui); c = typ(w)
    if c in bad: return None
    options = [(a,b,0),(b,a,1)]
    if sum(c)-len(c)<=4:
        options += [(a,c,2),(c,a,3),(b,c,4),(c,b,5)]
    least = min(x[:2] for x in options)
    codes = []
    for h,k,i in options:
        if (h,k)!=least: continue
        if i==0: p,q=u,v
        elif i==1: p,q=v,u
        elif i==2: p,q=ui,w
        elif i==3: p,q=w,ui
        elif i==4: p,q=inv(v),inv(w)
        else: p,q=inv(w),inv(v)
        codes.append(paircanon(p,q))
    return ("x",min(codes))
'''
(work/"mom.py").write_text(src)
sys.path.insert(0,str(work))
from mom import I,typ,inv,mul,swap,moment
with (work/"base.pkl").open("rb") as f:
    reps,_,_,_ = pickle.load(f)
st = time.monotonic()
var = {}; rows = []; rhs = []
def vid(k): return var.setdefault(k,len(var))
T = list(combinations(I,2))
for s,h,u,g in reps:
    row = Counter()
    for i,j in T:
        v = swap(g,i,j)
        k = moment(u,v)
        if k is not None: row[vid(k)] += 1
    if s: row[vid(("q",s))] -= 1
    rows.append({j:x for j,x in row.items() if x})
    rhs.append(int(not s))
ii,jj,dd = zip(*((i,j,x) for i,r in enumerate(rows) for j,x in r.items()))
keys = list(var)
A = coo_matrix((dd,(ii,jj)),shape=(len(rows),len(keys)),dtype=np.int64).tocsr()
b = np.array(rhs,dtype=np.int64)
with (work/"full.pkl").open("wb") as f: pickle.dump((keys,A,b),f)
print("full orbit LP",A.shape,A.nnz,"built in",round(time.monotonic()-st,2),flush=True)
qids = [(k[1],j) for j,k in enumerate(keys) if k[0]=="q"]
for lb in (1e-6,0.0):
    res = linprog(np.zeros(len(keys)),A_eq=A,b_eq=b,bounds=(lb,1),method="highs")
    print("search lower bound",lb,"status",res.status,res.message,flush=True)
    if res.success:
        np.save(work/"full_float.npy",res.x)
        print("q",[(s,res.x[i]) for s,i in qids],"max residual",np.max(abs(A@res.x-b)),
              "above lower bound",np.sum(res.x>lb+1e-11),flush=True)
        break
print("seconds",round(time.monotonic()-st,2))
```
