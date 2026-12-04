```python
from math import comb
from collections import Counter
import json
import tempfile

H, s, cutoff = 11, 5, 2000
types = [(a, j-a) for j in range(s) for a in range(j+1)]

def S(d, k):
    return sum(comb(d, j) for j in range(k+1))

def compatible(x, y):
    a, u, b = x
    e, v, f = y
    need = max(a+e, u.bit_count()+v.bit_count()+b+f-H)
    height = best = 0
    for h in range(H):
        height += ((u >> h) & 1) + ((v >> h) & 1) - 1
        best = max(best, height)
    return best >= need

layers = [[(a,u,b) for u in range(1 << H)
           if compatible((a,u,b), (a,u,b))] for a,b in types]
N = [len(layer) for layer in layers]
assert N == [[2048,1124,464,134,24][a+b] for a,b in types]
pins = [(i,(1 << (2*i))-1,s-i) for i in range(s+1)]
neighbors = [[sum(compatible(pin, v) for v in layer) for layer in layers]
             for pin in pins]

# Within a single type, the middle words themselves must be
# 2a-intersecting and 2b-union. Apply Harris-Kleitman to their
# increasing/decreasing closures, then Katona to each closure.
def one(t):
    return 1 << H if t == 0 else 2*S(H-1, (H-1-t)//2)

type_cap = [one(2*a)*one(2*b)//(1 << H) for a,b in types]
interior_cap = [min(x,y) for x,y in zip(N,type_cap)]
pin_cap = [[min(x,y) for x,y in zip(row,type_cap)] for row in neighbors]

def W(z):
    return sum(t*comb(z,j) for j,t in enumerate((2048,1124,464,134,24)))

# Exact Newton-basis positivity certificate for the infinite tail.
vals = [161*M**4-10*W(2*M) for M in range(cutoff,cutoff+5)]
diffs = []
while vals:
    diffs.append(vals[0])
    vals = [y-x for x,y in zip(vals,vals[1:])]
assert min(diffs)>0 and 161*120 < 10*cutoff
print("tail forward differences at 2000:", diffs)

D = [[S(t+2*i,i) for i in range(6)] for t in range(cutoff)]
C = [[comb(t,i) for i in range(6)] for t in range(cutoff)]
Wtab = [W(z) for z in range(2*cutoff)]

def pin_U(p,q,i):
    c = s-i
    m,d,r = p+2*i, q+2*c+1, c+1
    # Cancel both possible rational densities against their binomials.
    return D[p][i]*S(d,c) + sum(
        max((comb(m-1,k-1) if k else 0)*comb(d,r),
            comb(m,k)*comb(d-1,r-1)) for k in range(i+1))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

counts = Counter()
by_pin = Counter()
jobs = []
for q in range(1,cutoff):
    for p in range(1,q+1):
        P = 2*max(x*y for x,y in zip(D[p],reversed(D[q])))
        w = Wtab[p+q]
        counts["unordered pairs"] += 1
        if 2*w <= P:
            continue
        if w + max(x*y for x,y in zip(C[p],reversed(C[q]))) <= P:
            continue
        counts["pairs past weight filter"] += 1
        pw = [C[p][a]*C[q][b] for a,b in types]
        if w>P:
            counts["interior past raw weight"] += 1
            ub = dot(interior_cap,pw)
            if ub>P:
                if p==1:
                    counts["interior closed by (1.1)"] += 1
                else:
                    jobs.append((p,q,-1,P,ub))
                    counts["interior to cover"] += 1
        for left,right in ([(p,q)] if p==q else [(p,q),(q,p)]):
            weights = pw if left==p else [C[left][a]*C[right][b] for a,b in types]
            for i in range(6):
                bw = C[left][i]*C[right][5-i]
                if not bw or w+bw<=P:
                    continue
                counts["oriented pins past weight"] += 1
                ub = pin_U(left,right,i)
                if ub<=P:
                    counts["pins closed by U"] += 1
                    continue
                counts["pins past U"] += 1
                ub = min(ub,bw+dot(pin_cap[i],weights))
                if ub<=P:
                    counts["pins closed by neighbor weights/type caps"] += 1
                elif p==1:
                    counts["pins closed by (1.1)"] += 1
                else:
                    jobs.append((left,right,i,P,ub))
                    counts["pins to cover"] += 1
                    by_pin[i] += 1

print("interior profiles:",sum(N),"; pinned interior neighbor counts:",
      [sum(row) for row in neighbors])
print("filter counts:",dict(counts))
print("pinned survivors by i:",dict(sorted(by_pin.items())))
for name,sub in (("interior",[j for j in jobs if j[2]<0]),
                 ("pinned",[j for j in jobs if j[2]>=0])):
    if sub:
        print(name,"max M:",max(max(j[:2]) for j in sub),
              "; first five (p,q,i,P,upper):",sub[:5])
with tempfile.NamedTemporaryFile(mode="w",prefix="iu-h11-",suffix=".json",
                                 delete=False) as f:
    json.dump(jobs,f,separators=(",",":"))
    print("surviving cover jobs:",f.name)
```
