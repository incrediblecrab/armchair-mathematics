```python
from itertools import combinations, permutations
from functools import lru_cache
import sympy as s

data = [
("4211","046 057 147 156 267"),("4211","046 057 147 256 367"),
("332","036 047 137 146 256"),("332","036 047 137 156 246"),
("3221","035 046 136 147 237 245"),("3221","035 046 136 157 237 245"),
("3221","035 047 136 157 237 245"),("3221","035 047 136 157 237 246"),
("3221","035 047 145 246 257 367"),("311111","034 056 135 147 246 257 367"),
("22211","024 035 067 126 137 257 346"),("22211","024 035 067 126 147 257 346"),
("22211","024 036 057 127 135 146 256"),("22211","024 036 057 127 135 256 467"),
("22211","024 036 057 127 146 256 347"),("2111111","023 045 067 124 136 157 256 347")]
x,y = s.symbols('x y')
def cross(a,b):
    return tuple(s.expand(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]) for i in range(3))
def prim(a):
    d=s.gcd_list(a)
    if d==0: return (0,0,0)
    return tuple(s.cancel(v/d) for v in a)
def fac(f):
    return {str(a) for a,b in s.factor_list(f)[1]}
def mask(a):
    return sum(1<<v for v in a)
for idx,(sizes,ts) in enumerate(data,1):
    groups=[]; i=0
    for z in map(int,sizes):
        groups.append(tuple(range(i,i+z))); i+=z
    rich=[set(map(int,t)) for t in ts.split()]+[set(G)|{8} for G in groups if len(G)>1]
    mrich=list(map(mask,rich))
    col={t for L in rich for t in combinations(sorted(L),3)}
    def nc(m,v):
        return sum(v in L and (mask(L)&m).bit_count()>=2 for L in rich)
    @lru_cache(None)
    def opt(m):
        if m==511: return 0,(),()
        cand=[]
        for v in range(9):
            if m>>v&1: continue
            n=nc(m,v); d=max(0,2-n)
            cost,ds,order=opt(m|1<<v)
            cand.append((cost+d,(d,)+ds,(v,)+order))
        return min(cand)
    options=[]
    for f in combinations(range(9),4):
        if not any(t in col for t in combinations(f,3)):
            cost,ds,order=opt(mask(f))
            options.append((cost,ds,f,order))
    cost,ds,f,order=min(options)
    P=dict(zip(f,((1,0,0),(0,1,0),(0,0,1),(1,1,1))))
    symbols=iter((x,y))
    for v in order:
        span=[sorted(L & P.keys())[:2] for L in rich if v in L and len(L & P.keys())>=2]
        if len(span)>=2:
            (a,b),(c,d)=span[:2]
            P[v]=prim(cross(cross(P[a],P[b]),cross(P[c],P[d])))
        elif span:
            a,b=span[0]; h=next(symbols)
            P[v]=prim(tuple(u+h*w for u,w in zip(P[a],P[b])))
        else:
            a,b,c=f[:3]; h,k=next(symbols),next(symbols)
            P[v]=prim(tuple(u+h*w+k*q for u,w,q in zip(P[a],P[b],P[c])))
    required=set(); forbidden=set(); failed=None
    for t in combinations(range(9),3):
        a,b,c=t
        D=s.expand(sum(u*v for u,v in zip(cross(P[a],P[b]),P[c])))
        if t in col:
            if D!=0: required.add(s.factor(D))
        elif D==0:
            failed=t; break
        else: forbidden.update(fac(D))
    reduced=[]
    if not failed:
        for D in sorted(required,key=str):
            reduced.append(s.prod(z**e for z,e in s.factor_list(D)[1] if str(z) not in forbidden))
    print("TYPE",idx,"frame",f,"order",order,"cost",cost,"impossible minor",failed,
          "residual",reduced)
    print("P", [P[j] for j in range(9)])
    print("excluded factors:",sorted(forbidden))
```
