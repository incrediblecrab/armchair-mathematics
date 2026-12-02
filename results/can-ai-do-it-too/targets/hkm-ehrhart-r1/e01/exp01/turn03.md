```python
from functools import cache
from math import comb
from fractions import Fraction
import sympy as S

y = S.symbols("y")
cases = {
    (3,3,3,3): (83571,-7615685,189849198,-1602884250,4965776431,-3452491665),
    (3,3,3,3,2): (1278059,-203796502,9911355597,-177499861396,1199300771669,-3053747869302,1935804366675),
    (3,3,3,2,2): (220013,-27129498,972506139,-12127443724,54197184723,-80729265978,15445462725),
}

@cache
def C(a,u,v):
    # Coefficient in (1-zw)^a / ((1-z)^a (1-w)^a).
    return sum((-1)**j*comb(a,j)*comb(a+u-j-1,u-j)*comb(a+v-j-1,v-j)
               for j in range(min(a,u,v)+1))

def direct_count(parts,s):
    # Impose every part bound directly; no subtraction of bad sets.
    dp = {(0,0):1}
    for a in parts:
        new = {}
        for (i,j),h in dp.items():
            for u in range(s-i+1):
                for v in range(min(s-j,s-u)+1):
                    key = (i+u,j+v)
                    new[key] = new.get(key,0) + h*C(a,u,v)
        dp = new
    return sum(dp.get((m,m),0) for m in range(s+1))

def variations(signs):
    z = [v for v in signs if v]
    return sum(i!=j for i,j in zip(z,z[1:]))

def sturm_signs(chain,c):
    return tuple(int(S.sign(p.LC() if c==S.oo else p.eval(c))) for p in chain)

polys = []
for parts,coeffs in cases.items():
    d = sum(parts)-1
    F = S.Poly.from_list(coeffs,y,domain=S.QQ)
    vals = [direct_count(parts,s) for s in range(d+1)]
    assert all(v*F.eval(-1)==(2*s+1)**(d%2)*F.eval(-(2*s+1)**2)
               for s,v in enumerate(vals))
    assert F.gcd(F.diff()).degree()==0
    delta = [sum((-1)**j*comb(d+1,j)*vals[k-j] for j in range(k+1))
             for k in range(d+1)]
    assert delta==delta[::-1]
    chain = F.sturm()
    print("parts",parts,"H(0..d)",vals,"delta first half",delta[:d//2+1],
          "F(-1)",F.eval(-1),"Sturm 0,+inf",
          sturm_signs(chain,0),sturm_signs(chain,S.oo))
    print("isolating intervals in y:",
          [(str(a),str(b)) for (a,b),m in F.intervals(eps=S.Rational(1,100))])
    polys.append(F)

F,G = polys[1:]
A,B = F.sturm(),G.sturm()
def tail(chain,c):
    return variations(sturm_signs(chain,c))-variations(sturm_signs(chain,S.oo))

for den in range(1,201):
    found=False
    for num in range(1,160*den+1):
        c=S.Rational(num,den)
        if c.q!=den or not F.eval(c) or not G.eval(c):
            continue
        a,b = tail(A,c),tail(B,c)
        if a-b not in (0,1):
            print("Tail obstruction at y =",c,": parent,child roots above sqrt(y):",a,b,
                  "Sturm signs:",sturm_signs(A,c),sturm_signs(B,c))
            found=True
            break
    if found:
        break

# Look for a short certificate using just signs (no Sturm divisions for part ii).
def root_boxes(f):
    return [ab for ab,k in f.intervals(eps=S.Rational(1,10**5))]
fb,gb = root_boxes(F),root_boxes(G)
def simple_between(lo,hi):
    for den in range(1,5000):
        k=int(S.floor(lo*den))+1
        if k<hi*den:
            return S.Rational(k,den)
    return (lo+hi)/2
if all(max(fb[i][1],gb[i][1]) < min(fb[i+1][0],gb[i+1][0]) for i in range(5)):
    grid=[S.Integer(0)]
    grid += [simple_between(max(fb[i][1],gb[i][1]), min(fb[i+1][0],gb[i+1][0]))
             for i in range(5)]
    grid += [S.ceiling(max(fb[-1][1],gb[-1][1]))+1]
    print("common sextic sign grid",grid)
    for f in (F,G):
        print("signs",tuple(S.sign(f.eval(z)) for z in grid))
    for i in range(6):
        if fb[i][1]<gb[i][0]:
            c=simple_between(fb[i][1],gb[i][0])
            print("reversed positive pair index",i+1,"cut y =",c,
                  "F(c),G(c) =",F.eval(c),G.eval(c))
```
