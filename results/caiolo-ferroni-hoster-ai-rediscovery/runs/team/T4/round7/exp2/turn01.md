```python
from itertools import product
from collections import Counter, defaultdict
from math import comb
import numpy as np
import sympy as sp

q = sp.Symbol("Q")
seed = ([0, 1, 2, 2, 3], [
    [(0,1)], [(0,1),(1,1)], [(0,1),(1,2),(2,1)],
    [(0,1),(1,3),(3,1)], [(0,1),(1,6),(2,3),(3,4),(4,1)]
])
r0, rows0 = seed
rows0 = [[(i,c,0) for i,c in row] for row in rows0]

def extend(r, rows, s):
    rr, out = [], []
    for v,row in enumerate(rows):
        rr.extend((r[v], r[v]+1))
        out.append([(2*i,c,e) for i,c,e in row])
        cone = []
        for i,c,e in row:
            cone.append((2*i,c*(4**r[i] if s=="4" else 1),
                         e+(r[i] if s=="Q" else 0)))
            cone.append((2*i+1,c,e))
        out.append(cone)
    return rr,out

def zeros(a,b):
    return np.zeros((a,b),dtype=object)

def compute(r, rows, roots):
    F = []
    for v,row in enumerate(rows):
        assert row[-1] == (v,1,0)
        if not v:
            F.append(np.array([[1]],dtype=object))
            continue
        k = r[v]
        width = max(e+F[i].shape[1] for i,c,e in row[:-1])
        groups = {}
        for i,c,e in row[:-1]:
            j = k-r[i]
            assert j > 0
            if j not in groups:
                groups[j] = zeros(r[i]+1,width)
            groups[j][:,e:e+F[i].shape[1]] += c*F[i]
        f = zeros(k+1,width)
        for j,g in groups.items():
            signed = g if j%2 else -g
            for a in range(j+1):
                f[a:a+g.shape[0]] += signed
        F.append(f)

    k = r[-1]
    width = max(e+F[i].shape[1] for i,c,e in rows[-1])
    h = zeros(k+1,width)
    chi = defaultdict(int)
    for i,c,e in rows[-1]:
        j = k-r[i]
        n = F[i].shape[1]
        h[j:,e:e+n] += (-1)**j*c*F[i]
        for b,val in enumerate(F[i][0]):
            chi[j,e+b] += (-1)**r[i]*c*val
    expected = {(0,0):1}
    for c,e in roots:
        new = defaultdict(int)
        for (a,b),val in expected.items():
            new[a+1,b] += val
            new[a,b+e] -= c*val
        expected = new
    assert {u:v for u,v in chi.items() if v} == dict(expected)
    assert not any(h[k]) and np.array_equal(h[:k], h[:k][::-1])
    h = h[:k]
    g = []
    for i in range((k-1)//2+1):
        a = h[i].copy()
        for j,p in enumerate(g):
            a -= comb(k-1-2*j,i-j)*p
        g.append(a)
    return [sp.Poly.from_list(list(reversed(a)),q,domain=sp.ZZ) for a in g]

def shiftcoeff(p,b):
    a = [int(x) for x in reversed(p.all_coeffs())]
    return [sum(a[i]*comb(i,j)*b**(i-j) for i in range(j,len(a)))
            for j in range(len(a))]

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def expand_h(vals):
    return [sum(v*comb(6-2*j,i-j) for j,v in enumerate(vals) if 0<=i-j<=6-2*j)
            for i in range(7)]

results = {}
prefixes = 0
def search(w,r,rows,roots):
    global prefixes
    g = compute(r,rows,roots)
    prefixes += 1
    if not w:
        assert [p.eval(0) for p in g] == [6,6]
    if len(w)==4:
        results[w] = (g,disc(g))
        return
    for s in "14Q":
        if s=="4" and "Q" in w:
            continue
        rr,nn = extend(r,rows,s)
        search(w+s,rr,nn,[(1,0)]+[(c*(4 if s=="4" else 1), e+int(s=="Q"))
                                   for c,e in roots])

search("",r0,rows0,[(1,0),(2,0),(3,0)])
print("prefix checks",prefixes,"words",len(results),"by Q count",Counter(w.count("Q") for w in results))
for b in (0,1,4):
    ok_g,ok_d = [],[]
    for w,(g,D) in results.items():
        def positive(p):
            a=shiftcoeff(p,b)
            return a[0]>0 and min(a)>=0
        if all(map(positive,g)): ok_g.append(w)
        if positive(D): ok_d.append(w)
    print("base",b,"gamma positive certificates",len(ok_g),"discriminant positive certificates",len(ok_d))
    if b==4:
        print("uncertified:",sorted(set(results)-set(ok_d)&set(results)))
        for w in sorted(set(results)-set(ok_g+[])):
            print("gamma uncertified",w)
print("discriminant degrees by number of Q steps",
      {i:sorted({int(D.degree()) for w,(_,D) in results.items() if w.count("Q")==i})
       for i in range(5)})
print("least shifted coefficient at 4 (including endpoints)",
      min((min(shiftcoeff(D,4)),w) for w,(_,D) in results.items()))
for w in ("1111","1Q1Q","Q1Q1","QQQQ"):
    g,D = results[w]
    vals = [int(p.eval(16)) for p in g]
    print(w,"Q=16 G",vals,"H",expand_h(vals),"disc",D.eval(16))
    if w=="1Q1Q":
        print(w,"symbolic gamma", [p.as_expr() for p in g])
for w,(g,D) in results.items():
    if min(shiftcoeff(D,4))<0 or D.eval(4)<=0:
        print("exact discriminant isolation Q>=4",w,D.intervals(inf=4,eps=sp.Rational(1,16)), "sign at 4",sp.sign(D.eval(4)))
```
