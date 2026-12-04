```python
from collections import Counter
from functools import cache
from math import factorial, gcd
from fractions import Fraction
import sympy as sp

seed = [(0,2),(2,4),(4,6),(6,8),(8,10),(0,4),(0,6),(0,8)]
arcs = [(1,3),(3,5),(5,7),(7,9),(1,9)]
weights = [
 (-1,-2,0,-1,0,-2,0,-1),(1,2,0,-2,1,1,-1,0),(0,0,2,1,-1,1,1,-1),
 (1,2,2,0,-2,1,2,1),(1,2,1,2,-2,1,0,1),(-1,-1,0,-1,2,0,0,1),
 (1,1,0,0,2,2,0,1),(2,-1,-2,-1,-1,0,2,1),(2,-1,-2,0,1,-2,0,1),
 (1,-1,2,1,1,0,2,1),(-1,0,-1,-2,0,-2,-1,-2),(2,0,1,2,1,0,2,2),
 (-1,1,0,1,2,2,0,1),(0,-1,0,-2,1,-1,2,0),(0,-2,2,1,2,1,0,1),
 (-1,2,1,2,2,-1,-2,-1)]
base = (1,1,2,3,5)
zero = (0,)*8
eye = [tuple(int(i==j) for j in range(8)) for i in range(8)]

@cache
def p(i,j):
    if i>j:
        return p(j,i)
    if j==i+1 or (i,j)==(0,10):
        return {zero:1}
    if (i,j) in seed:
        return {eye[seed.index((i,j))]:1}
    k = next(k for k,(a,b) in enumerate(seed) if i<a<j<b or a<i<b<j)
    a,b = seed[k]
    out = Counter()
    for P,Q in [(p(i,a),p(j,b)),(p(i,b),p(j,a))]:
        for u,c in P.items():
            for v,d in Q.items():
                out[tuple(x+y-t for x,y,t in zip(u,v,eye[k]))] += c*d
    return dict(out)

F = [p(*arc) for arc in arcs]
radix = 257
unit = [radix**i for i in range(8)]
def pack(u):
    return sum(a*b for a,b in zip(u,unit))
def unpack(a):
    u = []
    for _ in range(8):
        x = (a+128)%257-128
        u.append(x)
        a = (a-x)//257
    assert a==0
    return tuple(u)
assert max(max(u[j] for u in f)-min(u[j] for u in f)
           for f in F for j in range(8))*6+2 < 128

# P(t) = 720 A(6+t), in ascending monomial coefficients.
basis = []
b = [1]
for k in range(7):
    basis.append(tuple(x*(720//factorial(k)) for x in b))
    b = [v+(6-k)*u for u,v in zip(b+[0],[0]+b)]

def trim(a):
    while a and not a[-1]:
        a.pop()
    return tuple(a)

@cache
def interpolate(values):
    out = [0]*7
    row = values
    for b in basis:
        for i,c in enumerate(b):
            out[i] += row[0]*c
        row = tuple(v-u for u,v in zip(row,row[1:]))
    return trim(out)

def evaluate(P,t):
    v = 0
    for a in reversed(P):
        v = t*v+a
    return v

def difference(L,C,R):
    a = [0]*13
    for i,x in enumerate(C):
        for j,y in enumerate(C):
            a[i+j] += x*y
    for i,x in enumerate(L):
        for j,y in enumerate(R):
            a[i+j] -= x*y
    a = trim(a)
    if not a:
        return ()
    g = gcd(*a)
    return tuple(c//g for c in a)

T = sp.Symbol("t")
@cache
def tail(P):
    # Return method, failing D or None, and whether equality occurs at D>6.
    if not P:
        return "identically zero",None,True
    if all(c>=0 for c in P):
        return "Descartes: no positive root",None,False
    if P[-1]<0:
        D = 8
        while evaluate(P,D-6)>=0:
            D *= 2
        return "negative leading coefficient",D,False
    poly = sp.Poly.from_list(list(reversed(P)),T,domain=sp.ZZ)
    intervals = poly.intervals(inf=0,eps=sp.Rational(1,4))
    probes = {1}
    for (a,b),multiplicity in intervals:
        for h in (int(sp.floor(a)),int(sp.floor(b))):
            probes.update(t for t in (h-1,h,h+1,h+2) if t>=1)
    eq = False
    for t in sorted(probes):
        v = evaluate(P,t)
        if v<0:
            return "isolated roots",t+6,False
        eq |= (v==0)
    return "isolated roots",None,eq

def certificate(k,rot,m,V,u,j,D,Ps):
    center = tuple(D*v+t for v,t in zip(V,unpack(u)))
    vals = [evaluate(P,D-6) for P in Ps]
    assert all(v%720==0 for v in vals)
    L,C,R = (v//720 for v in vals)
    return dict(weight_index=k,weight=weights[k],rotation=rot,powers=m,D=D,
                vertex_per_D=V,offset=unpack(u),center=center,direction=j+1,
                coefficients=(L,C,R),difference=C*C-L*R)

degrees = Counter()
methods = Counter()
by_direction = Counter()
best = {}
equal_positive_small = equal_tail = total = 0
for k,w in enumerate(weights):
    vertices,steps = [],[]
    for f in F:
        scores = {u:sum(a*b for a,b in zip(w,u)) for u in f}
        v = max(f,key=scores.get)
        assert f[v]==1 and sum(s==scores[v] for s in scores.values())==1
        vertices.append(v)
        steps.append([(scores[v]-s,pack(u)-pack(v),f[u])
                      for u,s in scores.items() if 1<=scores[v]-s<=6])
    start = total
    for rot in range(5):
        m = base[rot:]+base[:rot]
        V = tuple(sum(n*v[j] for n,v in zip(m,vertices)) for j in range(8))
        layers = [{0:1}]+[{} for _ in range(6)]
        samples = [{0:1}]
        for D in range(1,8):
            for moves,n in zip(steps,m):
                for _ in range(n):
                    for d in range(6,0,-1):
                        dest = layers[d]
                        for cost,du,coef in moves:
                            if cost<=d:
                                for a,c in layers[d-cost].items():
                                    b = a+du
                                    dest[b] = dest.get(b,0)+coef*c
            samples.append({a:c for layer in layers for a,c in layer.items()})
        S = samples[6]
        assert S.keys()==samples[7].keys()
        vals = {a:tuple(s.get(a,0) for s in samples[:7]) for a in S}
        polys = {a:interpolate(row) for a,row in vals.items()}
        assert all(evaluate(P,1)==720*samples[7][a] for a,P in polys.items())
        zero_row = (0,)*7
        for j,e in enumerate(unit):
            for a,L in polys.items():
                u = a+e
                end = u+e
                if end not in polys:
                    continue
                C,R = polys.get(u,()),polys[end]
                Ps = (L,C,R)
                total += 1
                by_direction[j+1] += 1
                degrees[(len(L)+len(R)-2*len(C)) if C else 'missing'] += 1
                rows = (vals[a],vals.get(u,zero_row),vals[end])
                for D in range(1,7):
                    l,c,r = (row[D] for row in rows)
                    if c*c<l*r:
                        print("FAIL",certificate(k,rot,m,V,u,j,D,Ps),flush=True)
                        raise SystemExit
                    equal_positive_small += int(c>0 and c*c==l*r)
                method,bad,eq = tail(difference(*Ps))
                methods[method] += 1
                if bad is not None:
                    print("FAIL",certificate(k,rot,m,V,u,j,bad,Ps),flush=True)
                    raise SystemExit
                equal_tail += int(eq)
                for label in (1,6,64,"limit"):
                    if label=="limit":
                        if len(L)+len(R)<2*len(C):
                            num,den = 0,1
                        else:
                            assert len(L)+len(R)==2*len(C)
                            num,den = L[-1]*R[-1],C[-1]**2
                    else:
                        l,c,r = ((row[label] for row in rows) if label<=6 else
                                 (evaluate(P,label-6) for P in Ps))
                        if l*r==0:
                            continue
                        num,den = l*r,c*c
                    if label not in best or num*best[label][1]>den*best[label][0]:
                        best[label] = (num,den,certificate(k,rot,m,V,u,j,
                                              64 if label=="limit" else label,Ps),Ps)
    print("weight",k,"passed",total-start,flush=True)
print("TOTAL",total,"direction counts",sorted(by_direction.items()))
print("degree imbalance (flanks minus twice center)",degrees)
print("root certificates",methods,"distinct sign polynomials",tail.cache_info())
print("positive equalities at D=1,...,6",equal_positive_small,
      "triples with equality at some D>6",equal_tail)
for label,(n,d,cert,Ps) in best.items():
    print("max LR/C^2",label,Fraction(n,d),cert,
          "polynomials 720*(L,C,R) in ascending powers of D-6",Ps)
```
