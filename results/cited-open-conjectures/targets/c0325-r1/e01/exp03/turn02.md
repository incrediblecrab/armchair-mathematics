```python
from fractions import Fraction as F
from itertools import combinations
from collections import Counter, defaultdict
from math import gcd

V = [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
edges = list(combinations(range(6),2))

def primitive(v):
    d = gcd(*v)
    if next(x for x in v if x) < 0:
        d = -d
    return tuple(x//d for x in v)

def cross(u,v):
    a,b,c = u
    x,y,z = v
    return b*z-c*y, c*x-a*z, a*y-b*x

H = [primitive(cross((*V[i],1),(*V[j],1))) for i,j in edges] + [(0,0,1)]
ALL = (1<<16)-1
pencils = defaultdict(int)
for i,j in combinations(range(16),2):
    pencils[primitive(cross(H[i],H[j]))] |= (1<<i)|(1<<j)

# Independent chamber enumeration by an exact affine vertical sweep.
def intervals(values):
    s = sorted(set(values))
    return [s[0]-1] + [(a+b)/2 for a,b in zip(s,s[1:])] + [s[-1]+1]

critical = {F(x,z) for x,y,z in pencils if z}
critical.update(F(-c,a) for a,b,c in H if a and not b)
parent = {}
for x in intervals(critical):
    for y in intervals(F(-a*x-c,b) for a,b,c in H if b):
        val = [a*x+b*y+c for a,b,c in H]
        assert all(val)
        m = sum(1<<i for i,v in enumerate(val) if v>0)
        parent[m] = (x,y,1)
        parent[ALL^m] = (-x,-y,-1)
assert len(parent) == 2*(1+sum(f.bit_count()-1 for f in pencils.values()))

def indices(m):
    return [i for i in range(16) if m>>i&1]

def partition(m,p,flats,a):
    groups = [f^p for f in flats if f&p]
    choices = [0]
    for g in groups:
        choices += [q|g for q in choices if (q|g).bit_count()<=a]
    other = [f for f in flats if not f&p]
    for q in choices:
        if q.bit_count()!=a:
            continue
        r = m^p^q
        if all(min((f&q).bit_count(),(f&r).bit_count())==1 for f in other):
            return q,r

rows = defaultdict(Counter)
smallest = None
certificate = None
for k in range(8,13):
    for I in combinations(range(15),k):
        finite = sum(1<<i for i in I)
        for infinity in (0,1<<15):
            m = finite|infinity
            n = m.bit_count()
            flats = [g for f in pencils.values() if (g:=f&m).bit_count()>=2]
            e2 = sum(f.bit_count()-1 for f in flats)
            a = next((j for j in range(1,(n-1)//2+1)
                      if j*(n-1-j)==e2-(n-1)),None)
            if a is None:
                continue
            b = n-1-a
            Q = tuple(min(j,a,n-1-j)+1 for j in range(n))
            P = tuple(x+y for x,y in zip(Q+(0,),(0,)+Q))
            chambers = None
            for i in indices(m):
                p = 1<<i
                blocks = partition(m,p,flats,a)
                if blocks is None:
                    continue
                row = rows[k,bool(infinity)]
                if chambers is None:
                    chambers = {s&m:pt for s,pt in parent.items()}
                    assert len(chambers)==2*(1+e2)
                    row["arrangements"] += 1
                pos = [s for s in chambers if s&p]
                balanced, unbalanced = [], []
                for s in pos:
                    U = [0]*n
                    for t in pos:
                        U[(s^t).bit_count()] += 1
                    U = tuple(U)
                    if U==Q:
                        balanced.append(s)
                    elif tuple(x+y for x,y in zip(U+(0,),(0,)+U[::-1]))==P:
                        unbalanced.append((s,U))
                row["singleton choices"] += 1
                row["with balanced witness"] += bool(balanced)
                row["also an unbalanced seed-product base"] += bool(unbalanced)
                assert balanced
                key = (len(balanced),not bool(unbalanced),n,m,i)
                if smallest is None or key<smallest:
                    smallest = key
                    q,r = blocks
                    s = balanced[0]
                    certificate = {
                        "blocks (zero-based lexicographic edge IDs; infinity 15)":
                            ([i],indices(q),indices(r)),
                        "positive-side chamber count":len(pos),
                        "number of balanced bases on that side":len(balanced),
                        "point in balanced base":str(chambers[s]),
                        "same-side distance coefficients":Q,
                        "unbalanced seed-product bases on that side":len(unbalanced),
                    }
                    if unbalanced:
                        s,U = unbalanced[0]
                        certificate["unbalanced example (point, U)"] = (str(chambers[s]),U)
for key,row in sorted(rows.items()):
    print(key,dict(row))
print("Independent labeled enumeration; extremal positive control:",certificate)
```
