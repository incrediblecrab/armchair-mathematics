```python
import sympy as s
import signal
from itertools import combinations

rows = [
"012 03/56 046 136 057 147 26/37 27/15 67/2345",
"012 03/56 046 13/05 16/07 36/57 147 26/37 27/15 67/2345",
"012 03/56 046 36/05 16/07 13/57 147 26/37 27/15 67/2345",
"012 03/56 046 13/57 16/07 36/147/05 26/37 27/15 67/2345",
"012 03/56 046 36/57 16/07 26/13 147 37/05 27/15 67/2345",
"012 03/56 046 36/57 16/07 1347/05 26/15 27/35 245 67/23",
"012 03/56 046 136/057 147 26/37 27/15 67/2345",
"012 03/56 13/046/57 16/07 147 36/05 26/37 27/15 67/2345",
"012 03/56 13/046/57 16/07 36/147/05 26/37 27/15 67/2345",
"01/23 245 035 15/26 046 36/27 16/07 56/1347 57/02 67/12",
"01/23 245 03/67 05/27 047 357 17/26 15/06 1346/02 56/12",
"01/23 03/56 13/0246 16/05 36/07 257 147 37/15 67/345/12",
"123 145 03/16 25/17 05/67 35/0247 37/06 57/26 346 56/01",
"123 145 25/16 03/17 05/67 35/0247 37/06 57/26 346 56/01",
"123 145 03/67 25/17 05/16 35/0247 37/06 57/26 346 56/01",
"123 145 25/67 03/17 05/16 35/0247 37/06 57/26 346 56/01",
"123 03/56 146 26/57 06/17 0247/15 36/05 37/25 67/345/01",
]

def model(row):
    events = [[tuple(map(int,b)) for b in e.split('/')] for e in row.split()]
    arms = sorted((tuple(i for i in b if i != 4) for e in events for b in e if 4 in b),
                  key=lambda b:(-len(b),b))
    assert list(map(len,arms)) == [3,2,2]
    # The origin is the triple site. An invertible linear change makes
    # the three arm directions (1,0),(0,1),(1,1); scale one radius to 1.
    t = {i:s.Symbol("t"+str(i)) for arm in arms for i in arm}
    t[arms[0][0]] = s.Integer(1)
    var = tuple(v for v in t.values() if v.free_symbols)
    xy = {4:(0,0)}
    nz = []
    for arm,(dx,dy) in zip(arms,[(1,0),(0,1),(1,1)]):
        for i in arm:
            xy[i] = (dx*t[i],dy*t[i])
            nz.append(t[i])
        nz.extend(t[i]-t[j] for i,j in combinations(arm,2))
    eq,mid = [],[]
    for e in events:
        seg = [(xy[j][0]-xy[i][0],xy[j][1]-xy[i][1])
               for b in e for i,j in zip(b,b[1:])]
        a,b = seg[0]
        eq += [a*d-b*c for c,d in seg[1:]]
        if len(e)==1 and 4 in e[0] and len(e[0])==3:
            # At this event only A (the triple fiber), B, C interact.
            # Each of the 3 distinct AB slopes must occur among the AC slopes:
            # a BC match with an AB chord already implies an AC match.
            # Equal slope ranges force equal absolute horizontal distances
            # from A, hence B and C are opposite at equal radii.
            i,j = (i for i in e[0] if i!=4)
            mid.append(t[i]+t[j])
    return arms,var,nz,eq,mid

def simplify_basis(var,nz,eq):
    fac = [s.Poly(q,*var,domain=s.QQ) for q in nz if q.free_symbols]
    def strip(f):
        f=s.Poly(f,*var,domain=s.QQ)
        if f.is_zero:
            return f
        for g in fac:
            while True:
                q,r = f.div(g)
                if not r.is_zero:
                    break
                f=q
        return f.monic()
    work = {p.as_expr() for f in eq if not (p:=strip(f)).is_zero}
    while True:
        if s.Integer(1) in work:
            return [s.Integer(1)]
        gb = s.groebner(sorted(work,key=str),*var,order="grevlex",method="f5b")
        new = {strip(p.as_expr()).as_expr() for p in gb.polys}
        if new == {p.monic().as_expr() for p in gb.polys}:
            return sorted(new,key=str)
        work = new

def alarm(*args):
    raise TimeoutError
signal.signal(signal.SIGALRM,alarm)
for k,row in enumerate(rows):
    arms,var,nz,eq,mid = model(row)
    signal.alarm(12)
    try:
        g=simplify_basis(var,nz,eq+mid)
        print(k,"arms",arms,"midpoints",list(map(str,mid)),"basis",list(map(str,g)),flush=True)
    except TimeoutError:
        print(k,"timeout",flush=True)
    finally:
        signal.alarm(0)
```
