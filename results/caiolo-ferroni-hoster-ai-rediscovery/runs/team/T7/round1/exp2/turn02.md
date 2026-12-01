```python
from itertools import product
from math import comb, gcd
from collections import Counter, defaultdict
from sympy import ZZ
from sympy.polys.euclidtools import dup_discriminant

triples = [(k,i,j) for k,i,j in product(range(1,4),range(1,7),range(1,7))
           if i <= j and k+i+j >= 5]

def D(t):
    k,i,j = t
    return sum(v*(v-1)//2 for v in t) + k*(i+j)

def gammas(q):
    ga = [[1]]
    for n in range(1,7):
        a = ga[-1]
        ga.append([1]+[a[j-1]+q**j*a[j] for j in range(1,n)]+[1])
    bot = (0,0,0)
    aug, gs = {bot:[1]}, {}
    for t in product(range(4),range(7),range(7)):
        k,i,j = t
        if not i+j:
            continue
        r = sum(t)
        bands = [[0]*(r-d+1) for d in range(r+1)]
        for u in product(range(k+1),range(i+1),range(j+1)):
            l,p,s = u
            if u == t or (p+s == 0 and u != bot):
                continue
            d = r-sum(u)
            w = (-1)**(d+1)*ga[k][l]*ga[i][p]*ga[j][s]*q**((k-l)*(p+s))
            for z,v in enumerate(aug[u]):
                bands[d][z] += w*v
        h,f = [0]*r,[0]*(r+1)
        for d in range(1,r+1):
            for z,v in enumerate(bands[d]):
                for e in range(d):
                    h[z+e] += v
                f[z+d] += v
        for z,v in enumerate(h):
            f[z] += v
        aug[t] = f
        if t in targets:
            g = []
            for m in range((r-1)//2+1):
                g.append(h[m]-sum(g[z]*comb(r-1-2*z,m-z) for z in range(m)))
            gs[t] = g
    return gs

def interpolate(vals):
    # Recover an integer polynomial in y from its values at 0,1,...,B.
    a,fac = [],1
    while vals:
        n,rem = divmod(vals[0],fac)
        assert not rem
        a.append(n)
        fac *= len(a)
        vals = [b-v for v,b in zip(vals,vals[1:])]
    while len(a)>1 and a[-1]==0:
        a.pop()
    p = [a[-1]]
    for k in range(len(a)-2,-1,-1):
        p = [a[k]-k*p[0]]+[p[i-1]-k*p[i] for i in range(1,len(p))]+[p[-1]]
    return p

def ev(p,y):
    v = 0
    for a in reversed(p):
        v = v*y+a
    return v

def disc_at(g,y):
    a = [ev(p,y) for p in reversed(g)]
    assert a[0] != 0
    c = gcd(*a)
    return int(dup_discriminant([ZZ(v//c) for v in a],ZZ))*c**(2*len(a)-4)

targets = set(triples)
Bmax = max(map(D,triples))
# deg_y N(T,U) + D(U) <= D(T), so every gamma coefficient has degree <= D(T).
tables = [gammas(y+2) for y in range(Bmax+1)]
check = gammas(103)
stats = defaultdict(list)
fails = []
for t in sorted(triples,key=lambda t:(sum(t),t)):
    d = (sum(t)-1)//2
    g = [interpolate([tables[y][t][m] for y in range(D(t)+1)]) for m in range(d+1)]
    assert [ev(p,101) for p in g] == check[t]
    # The discriminant of a degree-d polynomial is homogeneous of degree 2d-2.
    B = (2*d-2)*max(len(p)-1 for p in g)
    disc = interpolate([disc_at(g,y) for y in range(B+1)])
    assert ev(disc,B+3) == disc_at(g,B+3)
    cert = (g[0],g[-1],disc)
    good = all(min(p)>=0 and p[0]>0 for p in cert)
    if not good:
        fails.append(t)
        print("not coefficient-certified",t,
              [(len(p)-1,sum(v<0 for v in p),p[0]>0,p[-1]>0) for p in cert],flush=True)
    stats[d].append((len(disc)-1,good,all(min(p)>0 for p in g),all(min(p)>0 for p in cert)))
    if t == (3,6,6):
        print("largest type",t,"gamma coefficient degrees",[len(p)-1 for p in g],
              "discriminant degree",len(disc)-1,"sign changes in shifted discriminant",
              sum(a*b<0 for a,b in zip(disc,disc[1:])),flush=True)
for d,rows in sorted(stats.items()):
    print("G degree",d,"cases",len(rows),"discriminant degree range",
          (min(v[0] for v in rows),max(v[0] for v in rows)),
          "certified",sum(v[1] for v in rows),"strictly positive shifted gamma coefficients",
          sum(v[2] for v in rows),"strictly positive shifted endpoint/discriminant coefficients",
          sum(v[3] for v in rows))
print("total",len(triples),"uncertified",fails)
```
