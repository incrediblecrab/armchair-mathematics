```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="level_chain_"))
src = r'''
from functools import cache
from itertools import product
from math import comb
from collections import Counter

@cache
def ci(v,q):
    u = [1]
    for d in (2,)*q + (3,)*(v-q):
        w = [0]*(len(u)+d-1)
        for i,x in enumerate(u):
            for j in range(d):
                w[i+j] += x
        u = w
    return tuple(u)

@cache
def bound(i,n):
    if n == 0:
        return 0
    if i == 0:
        return 5 if n == 1 else -1
    rem, out = n, 0
    for j in range(i,0,-1):
        if not rem:
            break
        t = j
        while comb(t+1,j) <= rem:
            t += 1
        rem -= comb(t,j)
        out += comb(t+1,j+1)
    return out - int(i >= 2)

def trim(h):
    h = tuple(h)
    return h[:next((i+1 for i in reversed(range(len(h))) if h[i]),0)]

def growth(h):
    return not any(x < 0 for x in h) and (not any(h) or h[0] == 1) and all(
        y <= bound(i,x) for i,(x,y) in enumerate(zip(h,h[1:])))

def link(h,u):
    h = tuple(h) + (0,)*(len(u)-len(h))
    return tuple(x-y for x,y in zip(u,h[::-1]))

@cache
def fits(h,v,q):
    h = trim(h)
    u = ci(v,q)
    if len(h)>len(u) or any(x>y for x,y in zip(h,u)):
        return False
    for z in (h,trim(link(h,u))):
        if not growth(z):
            return False
        if not z:
            continue
        e = z[1] if len(z)>1 else 0
        if e>v:
            return False
        z2 = z[2] if len(z)>2 else 0
        q1 = max(0,q-(v-e),int(z2 < comb(e+1,2)))
        if (e,q1)!=(v,q) and not fits(z,e,q1):
            return False
    return True

def candidates():
    U = ci(5,0)
    old = (1,5,15,25,29,27,16,6,1,0,0)
    for t,b2 in product(range(7,12),(14,15)):
        a8 = 15-b2
        for a3,a4,a5 in product(range(31),range(46),range(52)):
            a6 = 104-t-a3-a4-a5
            if not 0<=a6<=45:
                continue
            a = (1,5,15,a3,a4,a5,a6,t-a8,a8,0,0)
            b = link(a,U)
            if a!=old and growth(a) and growth(b):
                g = a if b2==15 else link(b[:10],ci(5,1))
                yield t,b2,a,b,g

@cache
def first_rows(q):
    u = ci(5,q)
    s = len(u)-4
    rows = []
    for mid in product(*(range(1,x+1) for x in u[1:s//2+1])):
        left = (1,)+mid
        h = left + (left[::-1] if s%2 else left[-2::-1])
        if fits(h,5,q):
            rows.append(h)
    return tuple(rows)
'''
(work/"sieve.py").write_text(src)
exec(src)
print("private workspace:", work)
print("CI vectors:", ci(5,0), ci(5,1))
for q in (0,1):
    rows = first_rows(q)
    print("q, symmetric first rows, counts by embedding dimension:", q,len(rows),
          sorted(Counter(h[1] for h in rows).items()))
    print("componentwise-minimal first rows:",
          [h for h in rows if not any(w!=h and all(x<=y for x,y in zip(w,h)) for w in rows)])
C = list(candidates())
print("paired-growth superset after logged exclusion:",len(C))
print("counts (t,b2):",sorted(Counter((t,b2) for t,b2,*_ in C).items()))
print("cap itself fails quotient/link tests:",
      sorted(Counter((t,b2) for t,b2,a,b,g in C if not fits(g,5,int(b2==14))).items()))
print("lex tuple and predicted maximum:",
      (om:=sorted((a for a in product(range(4),repeat=6) if sum(a)==3 and 3 not in a[1:5]),
                  reverse=True)[7]),sum(x*3**(4-i) for i,x in enumerate(om[:5])))
```
