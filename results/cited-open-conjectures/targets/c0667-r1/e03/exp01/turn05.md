```python
from functools import cache
import sympy as s

rows = [
    ("20200","2110110",14), ("300200","30110110",16),
    ("203000","2210101200",11), ("4000200","400110110",17),
    ("3010200","310110110",12), ("2020200","202110110",10),
    ("2020110","2120011110",7), ("2021010","212001200",9),
    ("50000200","5000110110",17), ("40010200","4010110110",11),
    ("30020200","3002110110",8), ("30021010","3012001200",8),
    ("30200200","3200110110",8), ("30200110","3110110110",8),
    ("20300200","2030110110",8), ("20120200","2012110110",6),
    ("21020200","2102110110",6)
]

@cache
def decode(text):
    it = iter(map(int,text))
    def node():
        return tuple(node() for _ in range(next(it)))
    t = node()
    assert next(it,None) is None
    return t

x = s.symbols('x')
X = s.Poly(x,x,domain=s.ZZ)
one = X**0

@cache
def PD(t):
    D, v = one, 0*one
    for u in t:
        p,e = PD(u)
        v,D = v*p+D*e,D*p
    return X*D-v,D

def joined(a,b,d):
    p,e = PD(a)
    for _ in range(d-1):
        p,e = X*p-e,p
    q,f = PD(b)
    return p*q-e*f

@cache
def gap(p):
    rr = p.intervals(eps=s.Rational(1,2**90))
    assert sum(m for _,m in rr) == p.degree()
    (l1,u1),m = rr[-1]
    (l2,u2),_ = rr[-2]
    assert m == 1 and l1 > u2
    return l1-u2,u1-l2

def comet(n,k):
    return joined(((),)*k,((),)*k,n-2*k-1)

@cache
def comets(n):
    gs = [gap(comet(n,k)) for k in range((n-2)//2+1)]
    gl = min(l for l,u in gs)
    gu = min(u for l,u in gs)
    return gl,gu,tuple(k for k,(l,u) in enumerate(gs) if l<=gu)

finite = []
polys = set()
for i,(ac,bc,cut) in enumerate(rows,1):
    for d in range(1,cut):
        n = len(ac)+len(bc)+d-1
        p = joined(decode(ac),decode(bc),d)
        assert p.degree()==n and p.nth(n-2)==1-n
        polys.add(p)
        lo,hi = gap(p)
        gl,gu,ks = comets(n)
        assert gl>0
        finite.append((lo/gu,hi/gl,i,d,n,ks,lo,hi,gl,gu))

def scaled(l,u,scale):
    return int(s.floor(l*scale)), int(s.ceiling(u*scale))

print("Finite trees, distinct polynomials, order range, count at n>=21:",
      len(finite),len(polys),(min(v[4] for v in finite),max(v[4] for v in finite)),
      sum(1 for v in finite if v[4]>=21))
print("Strict losses, wins, unresolved:",
      sum(1 for v in finite if v[0]>1),
      sum(1 for v in finite if v[1]<1),
      sum(1 for v in finite if v[0]<=1<=v[1]))
print("Per-pair finite minima: pair, d, n, minimizing comet k, ratio enclosure scaled by 1024")
for i in range(1,18):
    vs = [v for v in finite if v[2]==i]
    upper = min(v[1] for v in vs)
    for rl,ru,_,d,n,ks,*_ in vs:
        if rl<=upper:
            print(i,d,n,ks,scaled(rl,ru,1024))

for label,vs in [('all',finite),('n>=21',[v for v in finite if v[4]>=21])]:
    upper = min(v[1] for v in vs)
    for rl,ru,i,d,n,ks,l,u,gl,gu in vs:
        if rl>upper:
            continue
        print(label,"closest (pair,d,n,k):",i,d,n,ks,
              "gap and G_n scaled by 2^72:",scaled(l,u,2**72),scaled(gl,gu,2**72),
              "ratio scaled by 10^6:",scaled(rl,ru,10**6))
        ac,bc,_ = rows[i-1]
        print("  joined polynomial factored:",
              s.factor(joined(decode(ac),decode(bc),d).as_expr()))
        for k in ks:
            print("  comet polynomial factored:",s.factor(comet(n,k).as_expr()))
```
