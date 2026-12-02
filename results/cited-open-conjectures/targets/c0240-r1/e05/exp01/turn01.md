```python
from itertools import permutations
from collections import Counter
from fractions import Fraction as F
import json

perms = list(permutations(range(3)))
sym = [tuple(3*i+j for i in p for j in q) for p in perms for q in perms]

def relabel(s):
    d = {}
    return tuple(d.setdefault(v, len(d)) for v in s)

def patterns(s=()):
    i = len(s)
    if i == 9:
        if s == min(relabel(s[j] for j in p) for p in sym):
            yield s
        return
    used = set(s[i-i%3:i]) | set(s[i%3:i:3])
    for v in range(min(6, max(s, default=-1)+2)):
        if v not in used:
            yield from patterns(s+(v,))

def bez(a,b):
    if b == 0:
        return abs(a), (1 if a >= 0 else -1), 0
    g,x,y = bez(b,a%b)
    return g,y,x-(a//b)*y

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

# A connected solution component is p+M*z in (Q/Z)^4.
def cut(p,M,v):
    c = -dot(p,v) % 1
    cols = list(zip(*M))
    w = [dot(v,col) for col in cols]
    if not any(w):
        if not c:
            yield p,M
        return
    i = min((i for i in range(len(w)) if w[i]), key=lambda i:abs(w[i]))
    w[0],w[i] = w[i],w[0]
    cols[0],cols[i] = cols[i],cols[0]
    for j in range(1,len(w)):
        if w[j]:
            a,b = w[0],w[j]
            g,x,y = bez(a,b)
            A,B = cols[0],cols[j]
            cols[0] = tuple(x*u+y*t for u,t in zip(A,B))
            cols[j] = tuple(-(b//g)*u+(a//g)*t for u,t in zip(A,B))
            w[0],w[j] = g,0
    N = [tuple(col[i] for col in cols[1:]) for i in range(len(p))]
    for j in range(abs(w[0])):
        t = (c+j)/w[0]
        yield tuple((a+t*b)%1 for a,b in zip(p,cols[0])), N

def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))

E = [tuple(int(i==j) for j in range(4)) for i in range(4)]
Z = (0,0,0,0)
table = [tuple(i+j for i,j in zip(u,v)) for u in [Z,*E[:2]] for v in [Z,*E[2:]]]
counts,real,dimensions = Counter(),Counter(),Counter()
out = []
for s in patterns():
    k = max(s)+1
    counts[k] += 1
    first = [s.index(i) for i in range(k)]
    comps = [((F(0),)*4,E)]
    for j,l in enumerate(s):
        if j != first[l]:
            v = diff(table[j],table[first[l]])
            comps = [new for p,M in comps for new in cut(p,M,v)]
    ok = 0
    for p,M in comps:
        vals = [(dot(v,p)%1,tuple(dot(v,c) for c in zip(*M))) for v in table]
        if relabel(vals) != s:
            continue
        r = len(M[0])
        D = [(vals[j][0], vals[j][1]+(0,)*(6-k)) for j in first]
        D += [(F(0),(0,)*r+tuple(int(i==j) for j in range(6-k))) for i in range(6-k)]
        out.append(dict(pattern=s,k=k,anchor=[s[0],s[3],s[6]],
                        D=[[u.numerator,u.denominator,*v] for u,v in D]))
        ok += 1
        dimensions[k,r+6-k] += 1
    real[k] += bool(ok)

with open("six_anchor_templates.json","w") as f:
    json.dump(out,f)
print("k : combinatorial orbits, realizable orbits (row/column permutations, no transpose)")
for k in sorted(counts):
    print(k,counts[k],real[k])
print("(k, free dimension after adjoining extras): connected templates",sorted(dimensions.items()))
print("templates:",len(out))
for k in sorted(counts):
    sample = next((t for t in out if t["k"]==k),None)
    print("sample",k,sample)
```
