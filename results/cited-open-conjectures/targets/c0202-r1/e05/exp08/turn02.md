```python
from pathlib import Path
import sys, json, time
from collections import Counter

work = Path("/tmp/dd59_cfvka8co")
sys.path.insert(0, str(work))
from slab import *

(work / "runflow.py").write_text(r'''
from slab import *
import networkx as nx

@lru_cache(None)
def runtrace(q,n):
    A = autom(q,n)
    # Store the preceding cyclic bit to mark precisely the transitions 0 -> 1.
    states = sorted({(j,b) for row in A for b,j in enumerate(row) if j >= 0})
    ix = {s:i for i,s in enumerate(states)}
    stride = (n+1)//2 + 1
    width = ((n+1+7)//8)*8
    edges = [(i,ix[j,b],width*(stride*b + int(prev == 0 and b == 1)))
             for i,(a,prev) in enumerate(states)
             for b,j in enumerate(A[a]) if j >= 0]
    # Pack the bivariate polynomial into an integer. A coefficient for any
    # one start state is <= 2^n, and no length-n path can have stride ascents.
    packed = 0
    d = len(states)
    for start in range(d):
        f = [0]*d
        f[start] = 1
        for _ in range(n):
            h = [0]*d
            for i,j,shift in edges:
                h[j] += f[i] << shift
            f = h
        packed += f[start]
    digits = (n+1)*stride
    data = packed.to_bytes(digits*(width//8),'little')
    C = {}
    for w in range(n+1):
        for r in range(stride):
            i = (w*stride+r)*(width//8)
            c = int.from_bytes(data[i:i+width//8],'little')
            if r == 0:
                c -= int(w == 0 and q == 0) + int(w == n and q <= rank((1<<n)-1))
            assert c >= 0 and c % n == 0, (q,n,w,r,c)
            if c:
                C[w,r] = c//n
    assert sum(C.values()) == ge(q,n)
    return C

def wr(x,n):
    y = ((x<<1) & ((1<<n)-1)) | (x>>(n-1))
    return x.bit_count(), (x & ~y).bit_count()

def typeslab(lo,hi,n):
    U,V = runtrace(lo,n),runtrace(hi,n)
    C = {t:U.get(t,0)-V.get(t,0) for t in U.keys() | V.keys()}
    assert min(C.values(), default=0) >= 0
    return {t:c for t,c in C.items() if c}

def flowtest(C,u,v):
    D = {t:2*c-int(t==u)-int(t==v) for t,c in C.items()}
    assert u in D and v in D and min(D.values()) >= 0
    even = sum(d for (w,r),d in D.items() if not w%2)
    odd = sum(D.values())-even
    G = nx.DiGraph()
    G.add_nodes_from(('s','t'))
    for (w,r),d in D.items():
        if not d:
            continue
        if w%2:
            G.add_edge((w,r),'t',capacity=d)
        else:
            G.add_edge('s',(w,r),capacity=d)
            for dw in (-1,1):
                for dr in (-1,0,1):
                    h = (w+dw,r+dr)
                    if D.get(h,0):
                        G.add_edge((w,r),h,capacity=min(d,D[h]))
    value = nx.maximum_flow_value(G,'s','t',flow_func=nx.algorithms.flow.preflow_push)
    return even,odd,value
''')

from runflow import *

n = 11
mins = sorted({min(rank(y) for y in rots(x,n)) for x in range(1,(1<<n)-1)})
for q in range(1025):
    lo = q << (n-10)
    ref = Counter(wr(gray(t),n) for t in mins if t >= lo)
    assert ref == runtrace(lo,n)
print("n=11: all 1025 joint weight/run threshold histograms match enumeration",flush=True)

n = 59
B = 1 << (n-10)
rows = json.loads((work/"bins.json").read_text())
start = time.monotonic()
bad = []
sizes = []
units = 0
joins = Counter()
for i,(q,a,b,W) in enumerate(rows):
    C = typeslab(q*B,(q+1)*B,n)
    assert [sum(c for (w,r),c in C.items() if w==k) for k in range(n+1)] == W
    even,odd,value = flowtest(C,wr(gray(a),n),wr(gray(b),n))
    if even != odd or even != value:
        bad.append((q,a,b,even,odd,value))
        print("flow obstruction",bad[-1],flush=True)
    units += value
    sizes.append(len(C))
    if i:
        prev = rows[i-1][2]
        x,y = gray(prev),gray(a)
        displayed = (x^y).bit_count()
        distance = min((x^z).bit_count() for z in rots(y,n))
        joins[displayed,distance] += 1
        if distance != 1:
            print("nonadjacent consecutive bin endpoints",prev,a,x,y,distance,flush=True)
    if (i+1)%50 == 0:
        print("bins finished",i+1,"seconds",round(time.monotonic()-start,1),flush=True)
(work/"flow_bad.json").write_text(json.dumps(bad))
print("bins",len(rows),"flow failures",bad,"sum of integral flow values",units,
      "expected if all passed",sum(sum(row[3])-1 for row in rows))
print("occupied types per bin min/max",min(sizes),max(sizes),
      "inter-bin joins (displayed,minimum rotational):count",dict(joins),
      "seconds",round(time.monotonic()-start,2))
```
