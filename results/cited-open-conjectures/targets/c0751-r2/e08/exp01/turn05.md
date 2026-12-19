```python
import sympy as s
from itertools import combinations
from collections import Counter

# Recheck all quotient types without using any spatial midpoint equations.
rows = """
012 03/56 046 136 057 147 26/37 27/15 67/2345
012 03/56 046 13/05 16/07 36/57 147 26/37 27/15 67/2345
012 03/56 046 36/05 16/07 13/57 147 26/37 27/15 67/2345
012 03/56 046 13/57 16/07 36/147/05 26/37 27/15 67/2345
012 03/56 046 36/57 16/07 26/13 147 37/05 27/15 67/2345
012 03/56 046 36/57 16/07 1347/05 26/15 27/35 245 67/23
012 03/56 046 136/057 147 26/37 27/15 67/2345
012 03/56 13/046/57 16/07 147 36/05 26/37 27/15 67/2345
012 03/56 13/046/57 16/07 36/147/05 26/37 27/15 67/2345
01/23 245 035 15/26 046 36/27 16/07 56/1347 57/02 67/12
01/23 245 03/67 05/27 047 357 17/26 15/06 1346/02 56/12
01/23 03/56 13/0246 16/05 36/07 257 147 37/15 67/345/12
123 145 03/16 25/17 05/67 35/0247 37/06 57/26 346 56/01
123 145 25/16 03/17 05/67 35/0247 37/06 57/26 346 56/01
123 145 03/67 25/17 05/16 35/0247 37/06 57/26 346 56/01
123 145 25/67 03/17 05/16 35/0247 37/06 57/26 346 56/01
123 03/56 146 26/57 06/17 0247/15 36/05 37/25 67/345/01
""".strip().splitlines()

def check(row):
    events = [[tuple(map(int,b)) for b in e.split('/')] for e in row.split()]
    arms = sorted((tuple(i for i in b if i != 4) for e in events for b in e if 4 in b),
                  key=lambda b:(-len(b),b))
    assert tuple(map(len,arms)) == (3,2,2)
    t = {i:s.Symbol("t"+str(i)) for arm in arms for i in arm}
    t[arms[0][0]] = s.Integer(1)
    var = tuple(v for v in t.values() if v.free_symbols)
    xy, nz, eq = {4:(0,0)}, [], []
    for arm,(a,b) in zip(arms,((1,0),(0,1),(1,1))):
        for i in arm:
            xy[i]=(a*t[i],b*t[i])
            nz.append(t[i])
        nz.extend(t[i]-t[j] for i,j in combinations(arm,2))
    for e in events:
        seg=[(xy[j][0]-xy[i][0],xy[j][1]-xy[i][1])
             for block in e for i,j in zip(block,block[1:])]
        a,b=seg[0]
        eq.extend(a*d-b*c for c,d in seg[1:])
    factors=[s.Poly(f,*var,domain=s.QQ) for f in nz if f.free_symbols]
    def strip(p):
        p=s.Poly(p,*var,domain=s.QQ)
        if p.is_zero:
            return s.Integer(0)
        for f in factors:
            while True:
                q,r=p.div(f)
                if not r.is_zero:
                    break
                p=q
        return p.monic().as_expr()
    work={strip(p) for p in eq}-{s.Integer(0)}
    rounds=0
    while s.Integer(1) not in work:
        G=s.groebner(sorted(work,key=str),*var,order="grevlex",method="f5b")
        rounds+=1
        old={p.monic().as_expr() for p in G.polys}
        work={strip(p) for p in old}
        if work==old:
            break
    return s.Integer(1) in work,rounds

# Independent short certificate for type 9. Put 4 at the origin; arms
# (1,3,7), (0,6), (2,5) point along (1,0), (0,1), (1,1).
# 56 parallel to 1347 gives t6=t5=u. The three polynomials below
# are determinants for 15/26, 16/07 and 57/02, respectively.
a,b,c,u,e=s.symbols("a b c u e")  # t0,t2,t1,t5,t7
P=u*u-c*u+c*b
Q=c*a-u*e
R=e*(b-a)+u*a
print("type 9 determinant combination:",s.factor(u*R+(b-a)*Q-a*P),
      "(a,c nonzero and a != u)",flush=True)
summary=Counter()
for i,row in enumerate(rows):
    unit,rounds=check(row)
    summary[unit]+=1
    print(i,"unit" if unit else "inconclusive","GB rounds",rounds,flush=True)
print("planar-only unit certificates",summary[True],"of",len(rows))
```
