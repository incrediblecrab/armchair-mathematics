```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from math import gcd

# Normalize the height gap q-p to 1. In the upper hull write s=p/(q-p),
# k=K/(q-p). A reflection-invariant exposing functional has coordinate
# weights (a,b,c,c,b) and height coefficient 1.
# Score vectors are in the order (a,b,c,s,k,constant).
fixed = [(0,0,0,0,0,0), (1,0,0,0,0,0), (1,2,2,0,1,0),
         (0,2,0,1,0,1), (0,0,2,1,0,0)]
moving = [(0,1,0,0,0,0), (0,0,1,0,0,0), (1,1,0,1,0,0),
          (1,0,1,1,0,1), (0,1,1,1,0,1)]
# The remaining moving orbit has score b+c+s, strictly below b+c+s+1.
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))

def clean(rows):
    out = {}
    for v,strict in rows:
        d = reduce(gcd,map(abs,v),0) or 1
        v = tuple(x//d for x in v)
        if not any(v[:-1]):
            if v[-1]<0 or (v[-1]==0 and strict):
                return None
            continue
        out[v] = out.get(v,False) or strict
    return list(out.items())

def project(i,j):
    x,y = moving[i],moving[j]
    eq = sub(x,y)
    h = next(t for t in range(3) if eq[t])
    rows = [(sub(x,z),True) for z in fixed]
    rows += [(sub(x,z),False) for t,z in enumerate(moving) if t not in (i,j)]
    def subst(v):
        return tuple(abs(eq[h])*v[t]-(1 if eq[h]>0 else -1)*v[h]*eq[t]
                     for t in range(6) if t!=h)
    rows = clean((subst(v),strict) for v,strict in rows)
    for _ in range(2):
        if rows is None: return None
        pos = [(v,s) for v,s in rows if v[0]>0]
        neg = [(v,s) for v,s in rows if v[0]<0]
        new = [(v[1:],s) for v,s in rows if not v[0]]
        for u,su in pos:
            for v,sv in neg:
                new.append((tuple(u[0]*b-v[0]*a for a,b in zip(u[1:],v[1:])),su or sv))
        rows = clean(new)
    return rows

systems = {}
lines = {(F(0),F(0)),(F(5,2),F(5,2))}
knots = set()
for i,j in combinations(range(5),2):
    rows = project(i,j)
    if rows is None: continue
    limits, caps = [], set()
    for (a,b,c),strict in rows:
        if b:
            assert b<0 and strict
            caps.add((F(a,-b),F(c,-b)))
        else:
            assert a
            limits.append((a,c,strict))
            knots.add(F(-c,a))
    systems[i,j] = limits,caps
    lines.update(caps)
for (a,b),(c,d) in combinations(lines,2):
    if a!=c: knots.add((d-b)/(a-c))
knots = sorted(knots)

def val(line,s):
    return line[0]*s+line[1]
def threshold(s):
    # For fivefold rotations the two averaged orbit heights must lie
    # below the chord from the empty word to the full word.
    picks = [(F(0),F(0)),(F(5,2),F(5,2))]
    for limits,caps in systems.values():
        if all(a*s+c>0 if strict else a*s+c>=0 for a,c,strict in limits):
            if not caps: return None
            picks.append(min(caps,key=lambda line:val(line,s)))
    return max(picks,key=lambda line:val(line,s))

cuts = [None]+knots+[None]
intervals = []
for l,r in zip(cuts,cuts[1:]):
    s = r-1 if l is None else l+1 if r is None else (l+r)/2
    intervals.append(threshold(s))
def text(line):
    return "impossible" if line is None else f"k >= ({line[0]})s + ({line[1]})"
print("Exact upper-hull validity envelope, s=p/(q-p), k=K/(q-p):")
start = None
for i,x in enumerate(knots):
    left,right,point = intervals[i],intervals[i+1],threshold(x)
    pv = None if point is None else val(point,x)
    lv = None if left is None else val(left,x)
    if left!=right or pv!=lv:
        print(" interval",start,x,text(left))
        print(" at",x,"impossible" if pv is None else f"k >= {pv}")
        start = x
print(" interval",start,None,text(intervals[-1]))
print("Lower hull: use the same test with s=(H-q)/(q-p), k=4H/(q-p).")

def ok(s,k):
    t = threshold(s)
    return t is not None and k>=val(t,s)
def valid(H,K,p,q):
    d = q-p
    return ok(F(p,d),F(K,d)) and ok(F(H-q,d),F(4*H,d))
small = [(h,k,p,q) for p,q in combinations(range(-2,3),2)
         for h in range(1,4) for k in range(1,4) if valid(h,k,p,q)]
assert small==[(1,3,0,1),(2,3,0,1),(3,3,0,1)],small
print("Cross-check on the original 90:",small)
print("Face-valid extension through H,K=15, -4<=p<q<=4 (count and first H,K):")
for p,q in combinations(range(-4,5),2):
    hk = [(h,k) for h in range(1,16) for k in range(1,16) if valid(h,k,p,q)]
    if hk: print((p,q),len(hk),hk[0])
```
