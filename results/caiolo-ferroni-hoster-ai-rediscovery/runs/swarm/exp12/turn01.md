```python
from functools import cache
from math import comb, factorial
from collections import defaultdict
import sympy as sp
from sympy.polys.rings import ring

R, Q, K = ring("q,k", sp.ZZ)
c = sp.symbols("c")

def flag_gamma(fam, q):
    A = fam == "A"
    D = 5 if A else 2
    @cache
    def ga(n, r):
        if r == 0 or r == n:
            return 1
        return ga(n-1, r-1) + q**r * ga(n-1, r)

    ranks = [[] for _ in range(7)]
    for s in range(D+1):
        for a in range((2 if A else 7)+1):
            for b in range(7-s-a):
                ranks[s+a+b].append((s,a,b))

    # Binomial(k,b) is kept outside: b labels free points (A) or small pages (B).
    def below(t, u):
        s,a,b = t
        h,i,j = u
        return (ga(s,h) * (comb(a,i) if A else ga(a,i)) * comb(b,j)
                * q**((s-h)*(i+(0 if A else j))))
    def population(t):
        s,a,b = t
        return (ga(D,s) * (comb(2,a) if A else ga(7,a))
                * q**((D-s)*(a+(0 if A else b))))

    edges = {(t,r): [(u,below(t,u)) for u in ranks[r]
                      if all(i<=j for i,j in zip(u,t))]
             for ts in ranks for t in ts for r in range(sum(t))}
    pop = {t:population(t) for ts in ranks for t in ts}
    ending = [{(0,0,0):1}]
    f = [[1]+[0]*6]
    for mask in range(1,64):
        r = mask.bit_length()
        pre = mask ^ (1<<(r-1))
        v = {t:sum(w*ending[pre][u] for u,w in edges[t,pre.bit_length()])
             for t in ranks[r]}
        row = [0]*7
        for t,z in v.items():
            row[t[2]] += pop[t]*z
        f.append(row)
        ending.append(v)
    for i in range(6):
        for mask in range(64):
            if mask & (1<<i):
                f[mask] = [x-y for x,y in zip(f[mask],f[mask^(1<<i)])]
    return [[sum(f[63^s][b] for s in range(32)
                 if not (s & (s<<1)) and s.bit_count()==i)
             for b in range(7)] for i in range(4)]

# A rank <=6 terminal flat contributes internal flags of q-degree <=15:
# they inject into flags in its rank-dimensional vector span. The external
# population with binomial(k,b) removed has q-degree <=25 in either family.
def falling(j):
    p = [1]
    for i in range(j):
        p = [(-i*x+y) for x,y in zip(p+[0],[0]+p)]
    return p
fall = [falling(j) for j in range(41)]

def monomial_coeffs(vals):
    out = [0]*len(vals)
    for i in range(len(vals)):
        h, rem = divmod(vals[0], factorial(i))
        assert not rem
        for j,z in enumerate(fall[i]):
            out[j] += h*z
        vals = [y-x for x,y in zip(vals, vals[1:])]
    return out

def gamma_polys(fam):
    tab = [flag_gamma(fam,q) for q in range(41)]
    out = []
    for i in range(4):
        coeff = defaultdict(int)
        for b in range(7):
            p = monomial_coeffs([t[i][b] for t in tab])
            for j,u in enumerate(p):
                for l,v in enumerate(fall[b]):
                    coeff[j,l] += u*v*(720//factorial(b))
        out.append(R.from_dict({ij:z for ij,z in coeff.items() if z}))
    return out

def ev(p,q,k):
    return sum(int(z)*q**i*k**j for (i,j),z in p.items())

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def shift(p,axis,h):
    out = defaultdict(int)
    for (i,j),v in p.items():
        e = (i,j)[axis]
        for t in ([e] if h==0 else range(e+1)):
            key = (t,j) if axis==0 else (i,t)
            out[key] += int(v)*comb(e,t)*h**(e-t)
    return {ij:z for ij,z in out.items() if z}

for fam,power in [('A',3),('B',2)]:
    g = gamma_polys(fam)
    dx = disc(g)
    q_check = 43
    chk = flag_gamma(fam,q_check)
    for k in (0,1,6,9,83):
        assert [ev(p,q_check,k) for p in g] == [
            720*sum(z*comb(k,b) for b,z in enumerate(row)) for row in chk]
    k = 8 if fam=="A" else 8  # q=2, c=1 at both proposed crossovers
    sample = [ev(p,2,k)//720 for p in g]
    print(fam, "q=2 k=8 gamma",sample,"disc",disc(sample),flush=True)
    wt = max(i+power*j for i,j in dx)
    face = sum(int(v)*c**j for (i,j),v in dx.items() if i+power*j==wt)
    print("crossover: q-degree",wt,"leading discriminant of unscaled gamma",
          sp.factor(face/720**4),flush=True)
    shifted = shift(dx,0,2)
    print("discriminant bidegrees",max(i for i,j in dx),max(j for i,j in dx))
    for h in (0,1,2,4,6,12,24):
        d = shift(shifted,1,h)
        neg = [ij for ij,v in d.items() if v<0]
        print("shift q=2+u, k=%d+v:"%h,"terms",len(d),"negative",len(neg),
              "first",sorted(neg)[:5],"constant positive",d.get((0,0),0)>0)
        if not neg:
            break
    bad = []
    for k in range(25):
        d = defaultdict(int)
        for (i,j),v in shifted.items():
            d[i] += v*k**j
        if min(d.values())<0 or d[0]<=0:
            bad.append(k)
    print("fixed k<=24 failing q-shift coefficient test:",bad,flush=True)
```

