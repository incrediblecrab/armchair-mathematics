```python
from collections import Counter
from ctypes.util import find_library
from importlib.util import find_spec

print("Presburger backends:", {m: find_spec(m) is not None for m in ("islpy", "z3")},
      {m: find_library(m) for m in ("isl", "z3")}, flush=True)

# Try to extend the same zero-defect test beyond the length cutoff.
# First learn a finite affine formula for each interval's eight support numbers.
def act(s, p):
    u,v = p
    if s == 0: return 2-u,v
    if s == 1: return v,u
    return u,-v

def forms(p):
    u,v = p
    return u,-u,v,-v,u+v,-u-v,u-v,v-u

def polar(p):
    u,v = p
    A,m = sorted((abs(u),abs(v)), reverse=True)
    assert (A-m)%2 == 1
    return (abs(v)>abs(u), u<0, v<0), m, (A-m-1)//2

def point(sector,m,g):
    swap,nu,nv = sector
    A = m+2*g+1
    u,v = (m,A) if swap else (A,m)
    return (-u if nu else u),(-v if nv else v)

B = 48
o = (1,0)
Q = [o]
L = {o:2}
P = {o:{o}}
for p in Q:
    if L[p] == B: continue
    for s in range(3):
        q = act(s,p)
        if q not in L:
            L[q] = L[p]+1
            Q.append(q)
            P[q] = P[p] | {act(s,r) for r in P[p]}

shapes, corrections = {}, {}
count = Counter()
for w in Q:
    H = tuple(map(max, zip(*(forms(r) for r in P[w]))))
    shapes[w] = H
    box = {(u,v) for u in range(-H[1], H[0]+1) for v in range(-H[3],H[2]+1)
           if (u+v)%2 and all(a<=b for a,b in zip(forms((u,v)),H))}
    assert box == P[w]
    sec,m,g = polar(w)
    A = m+2*g+1
    corrections[w] = (L[w]-2*A-m, *(h-b for h,b in zip(H,[A]*4+[A+m]*4)))
    count["tops"] += 1
    count["pairs"] += len(box)
print("confirmed octagons", dict(count), flush=True)

def chart(w,M,G,par):
    sec,m,g = polar(w)
    return sec,min(m,M),min(g,G),m%2 if par else 0

def representative(key,M,G,par):
    sec,m,g,r = key
    if par and m==M and m%2!=r: m+=1
    return point(sec,m,g)

success = []
for M in range(7):
    for G in range(5):
        for par in (False,True):
            corrections_by_chart = {}
            for w in Q:
                k = chart(w,M,G,par)
                if corrections_by_chart.setdefault(k,corrections[w]) != corrections[w]:
                    break
            else:
                assert all(corrections[representative(k,M,G,par)]==v
                           for k,v in corrections_by_chart.items())
                success.append((len(corrections_by_chart),M,G,par))
print("smallest chart partitions (number, m cutoff, gap cutoff, needs m parity):",
      sorted(success)[:8])
if success:
    N,M,G,par = min(success)
    print("chosen chart parameters", M,G,par,"distinct correction vectors",len(set(corrections.values())))
    print("chart types per sector", sorted(Counter(k[0] for k in {chart(w,M,G,par) for w in Q}).items()))
    print("interior chart samples: sector, parity, (length correction, 8 support corrections)")
    for sec in sorted({polar(w)[0] for w in Q}):
        for r in range(2 if par else 1):
            m = max(1,M)
            if par and m%2!=r: m+=1
            w = point(sec,m,G)
            print(sec,r,corrections[w])
```
