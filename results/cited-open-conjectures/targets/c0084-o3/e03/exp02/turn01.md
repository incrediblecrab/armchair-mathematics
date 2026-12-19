```python
from collections import Counter, defaultdict, deque
from ctypes.util import find_library
from importlib.util import find_spec
from shutil import which

print("symbolic tools:", {s: bool(find_spec(s)) for s in ("islpy","z3","ppl","pysmt")},
      {s: find_library(s) for s in ("isl","z3")},
      {s: which(s) for s in ("z3","isl","barvinok","cvc5")})

# Encode an alcove by the image of (2,1), with translation unit 8.
E = (2,1)
def s(i,v):
    x,y = v
    return ((8-x,y),(y,x),(x,-y))[i]
def length(v):
    x,y = v
    return abs(x//4)+abs(y//4)+abs((x-y)//8)+abs((x+y)//8)
def reduced(v):
    word = []
    while v != E:
        i = next(i for i in range(3) if length(s(i,v)) < length(v))
        word.append(i)
        v = s(i,v)
    return tuple(word)
D = reduced((-16+2,-8+1))
print("translation word:", D)

def interval(word):
    I = {E}
    for i in reversed(word):
        I.update({s(i,v) for v in I})
    return I
def residue(v):
    x,y = v
    return (x%8,y%8)
def keys(v, target=False):
    x,y = v
    r,t = residue(v)
    rs = [(-r,t),(r,-t),(t,r),(-t,-r)] if target else [(r,t)]*4
    return [(i,a%8,b%8,c) for i,((a,b),c) in
            enumerate(zip(rs,(y,x,x+y,x-y)))]
def shape(I):
    by = defaultdict(list)
    for v in I:
        by[residue(v)].append(v)
    out = {}
    for rr,V in sorted(by.items()):
        F = [(x,y,x+y,x-y) for x,y in V]
        lo = tuple(map(min,zip(*F)))
        hi = tuple(map(max,zip(*F)))
        holes = [(x,y) for x in range(lo[0],hi[0]+1,8)
                 for y in range(lo[1],hi[1]+1,8)
                 if lo[2]<=x+y<=hi[2] and lo[3]<=x-y<=hi[3] and (x,y) not in I]
        out[rr] = (lo,hi,len(holes),holes[:2])
    return out
def run(n):
    w = D*n+(2,1)
    I = interval(w)
    top = (-16*n+1,-8*n-2)
    assert len(w)==length(top)==10*n+2 and top in I
    groups = Counter(k for v in I for k in keys(v))
    q = {v:sum(groups[k] for k in keys(v,True))-len(w) for v in I}
    assert min(q.values())==0 and q[top]==0
    P = {v for v in I if q[v]>0}
    def down(A, cover=False):
        if cover:
            labels = {(k,length(v)) for v in A for k in keys(v)}
            return {v for v in I if any((k,length(v)+1) in labels for k in keys(v,True))}
        m = {}
        for v in A:
            for k in keys(v):
                m[k] = max(m.get(k,-1),length(v))
        return {v for v in I if any(m.get(k,-1)>length(v) for k in keys(v,True))}
    seen = P | down(P)
    first = seen-P
    misses = first-down(P,True)
    failures = down(seen)-seen
    Z = I-P
    dep = Counter()
    for x,y in Z:
        r,t = (x+4)//8,(y+4)//8
        a,b = sorted((abs(r),abs(t)),reverse=True)
        dep[2*n-a,3*n-a-b]+=1
    sh = shape(I)
    print("n,|I|,zero,direct,cover-invisible,fail(frontier),maxheight(zero),octagon holes:",
          n,len(I),len(Z),len(first),len(misses),len(failures),
          max(len(w)-length(v) for v in Z),[val[2] for val in sh.values()])
    if n in (1,5,10):
        print("zero offsets:",sorted(dep.items())[:80])
    if n in (3,4):
        print("facet bounds:", sh)
    if failures:
        x = min(failures,key=length)
        print("candidate:",n,x,"word",reduced(x),"q",q[x])
    return len(failures)

for n in (*range(1,13),16,20):
    if run(n):
        break
```
