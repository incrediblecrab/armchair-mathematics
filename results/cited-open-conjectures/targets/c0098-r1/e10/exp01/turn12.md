```python
from collections import Counter, defaultdict
from itertools import combinations

p = 37
def norm(v):
    a = next(x for x in v if x % p)
    return tuple(x * pow(a, -1, p) % p for x in v)

def sub(u, v):
    return tuple((a-b) % p for a, b in zip(u, v))

def det(a, b, c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
               for i in range(3)) % p

# Calibrate the layer bound on the reported near miss using actual secants.
# Testing every secant line as the projection axis checks both positive
# and zero external-direction counts, without assuming the axis is richest.
H = [h for h in range(1,p) if pow(h,12,p)==1]
O = (0,0,0)
frame = [(1,0,0),(0,1,0),(0,0,1)]
S = sorted({O} | {tuple(h*a for a in v) for v in frame for h in H})
directions = {norm(sub(v,u)) for u,v in combinations(S,2)}
lines = {}
for u,v in combinations(S,2):
    a = norm(sub(v,u))
    t = next(i for i in range(3) if a[i])
    foot = tuple((u[i]-u[t]*a[i]) % p for i in range(3))
    lines[a,foot] = t
assert len(S)==p and len(H)==12 and det(*frame)==1
expected = set(frame) | {tuple((u[i]-h*v[i]) % p for i in range(3))
                         for u,v in combinations(frame,2) for h in H}
assert directions==expected

def K(a,b):
    return min(q*((a+q-1)//q+(b+q-1)//q-1)
               for q in (1,2,3,4,6,9,12,18,36))

summary = Counter()
for (a,foot),t in lines.items():
    def quotient(x):
        return tuple((x[i]-x[t]*a[i]) % p for i in range(3) if i!=t)
    F = defaultdict(Counter)
    k = 0
    for x in S:
        v = quotient(sub(x,foot))
        if any(v):
            F[norm(v)][next(c for c in v if c)] += 1
        else:
            k += 1
    carrying = Counter(norm(v) for d in directions if any(v:=quotient(d)))
    D = {ray:carrying[ray] for ray in F}
    U = {ray:tuple(sum(z>=s for z in hist.values())
                   for s in range(1,max(hist.values())+1)) for ray,hist in F.items()}
    exterior = [n for ray,n in carrying.items() if ray not in F]
    e = tuple(sum(n>=h for n in exterior) for h in range(1,p+1))
    L = [0]*p
    for i,j in combinations(F,2):
        for s,b in enumerate(U[i],1):
            for u,c in enumerate(U[j],1):
                h = min(p,s+u-1)
                internal = sum(ray not in (i,j) and d>=h for ray,d in D.items())
                L[h-1] = max(L[h-1],K(b,c)-internal)
    for m in range(p-2,-1,-1):
        L[m] = max(L[m],L[m+1])
    assert sum(exterior)==sum(e)==len(directions)-1-sum(D.values())
    assert all(l<=v for l,v in zip(L,e))
    summary[k,len(F),tuple(v for v in e if v),tuple(v for v in L if v)] += 1
    if a==frame[0] and foot==O:
        print("richest axis: k",k,"D",sorted(D.values()),"U",sorted(U.values()),
              "E allowed under violation",36-sum(D.values()),"E actual",sum(e))
print("H",H,"points",len(S),"frame determinant",det(*frame))
print("all normalized directions",sorted(directions),"count",len(directions))
print("(axis size, occupied rays, positive actual layers, positive bound layers): secant lines")
for key,n in sorted(summary.items()):
    print(key,n)
```
