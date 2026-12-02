```python
from functools import cache
from itertools import combinations
from math import comb
from collections import Counter, defaultdict
import sympy as sp

t = sp.Symbol("t")
X = 1 << 96

def subs(a):
    s = a
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & a

def mask(points):
    return sum(1 << (i-1) for i in points)

fano = {mask(c) for c in combinations(range(1, 8), 3) if c[0]^c[1]^c[2] == 0}
pairs = [(1,2),(3,4),(5,6),(7,8)]
vamos = {mask(a+b) for a,b in combinations(pairs,2) if (a,b) != (pairs[2],pairs[3])}
pappus = {mask(map(int,s)) for s in "123 456 157 247 168 348 269 359 789".split()}
cores = [("Fano",7,3,fano), ("non-Fano",7,3,fano-{mask((1,2,3))}),
         ("Vamos",8,4,vamos), ("Pappus",9,3,pappus)]

@cache
def multiplicities(k,u):
    # Coefficients of (1+y)^k (1+2y)^u.
    return tuple(sum(comb(k,v-b)*comb(u,b)*(1<<b)
                     for b in range(max(0,v-k),min(v,u)+1)) for v in range(k+u+1))

@cache
def root_data(a):
    p = sp.Poly.from_list(list(a[::-1]), gens=t, domain=sp.QQ)
    s = p.sqf_part()
    chain = s.sturm()
    def variations(signs):
        v = [sp.sign(x) for x in signs if x != 0]
        return sum(x != y for x,y in zip(v,v[1:]))
    vminus = variations([(-1)**h.degree()*h.LC() for h in chain])
    vzero = variations([h.eval(0) for h in chain])
    intervals = tuple((l,u) for (l,u), mult in s.intervals(eps=sp.Rational(1,10**8)))
    return s.degree(), vminus, vzero, intervals

def certificate(rows):
    rows = sorted(set(rows))
    dset = {len(a)-1 for a in rows}
    if len(dset) != 1 or any(a[0]<=0 or a[-1]<=0 for a in rows):
        return ("degree/endpoint mismatch", sorted(dset))
    d = dset.pop()
    iv = [root_data(a)[3] for a in rows]
    if any(len(z)!=d for z in iv):
        return "not all simple and real"
    cuts = []
    for i in range(d-1):
        lo = max(z[i][1] for z in iv)
        hi = min(z[i+1][0] for z in iv)
        if lo >= hi:
            return ("gap not certified",i,str(lo),str(hi))
        for den in range(1,2001):
            num = int(sp.ceiling(den*hi))-1
            if num > den*lo:
                c = sp.Rational(num,den)
                break
        else:
            c = (lo+hi)/2
        cuts.append(c)
    for a in rows:
        for i,c in enumerate(cuts):
            num,den = map(int,c.as_numer_denom())
            y = sum(v*num**j*den**(d-j) for j,v in enumerate(a))
            assert (-1)**(d-i-1)*y > 0
    return tuple(map(str,cuts))

def compute(name,n,h,forbidden):
    top = (1<<n)-1
    bases = [s for s in range(top+1) if s.bit_count()==h and s not in forbidden]
    rank = [max((s&b).bit_count() for b in bases) for s in range(top+1)]
    flats = [s for s in range(top+1) if all(rank[s|1<<i]>rank[s]
             for i in range(n) if not s>>i&1)]
    lower = {f:[g for g in flats if g&f==g] for f in flats}
    mu = {}
    for f in flats:
        mu[f] = -sum(mu[g] for g in lower[f] if g!=f) if f else 1
    rmax = h+n
    B = [(-1)**j*((X**(j+1)-1)//(X-1)) for j in range(rmax+1)]
    Z = [(-X)**j for j in range(rmax+1)]
    assert 2**(rmax-1)*(3*n)**rmax < X
    @cache
    def solve(f,a,k):
        # Restriction to core flat f, triangles at a, and k extra coloops.
        r = rank[f]+a.bit_count()+k
        if not r:
            return 1,1
        sums = [0]*(r+1)
        for g in lower[f]:
            inside = a&g
            counts = multiplicities(k,(a^inside).bit_count())
            for b in subs(inside):
                j0 = r-rank[g]-b.bit_count()
                for v,c in enumerate(counts):
                    j = j0-v
                    if j:
                        sums[j] += c*solve(g,b,v)[0]
        aug = -sum(B[j]*sums[j] for j in range(1,r+1))
        dual = aug+sum(Z[j]*sums[j] for j in range(1,r+1))
        return aug,dual

    allrows = {}
    for q in range(n+1):
        r = h+q
        d = (r-1)//2
        corners = {}
        for a in range(top+1):
            if a.bit_count()>q:
                continue
            z = solve(top,a,q-a.bit_count())[1]
            coeff = []
            for _ in range(r):
                z,part = divmod(z,X)
                coeff.append(part)
            # H(1) <= 2^(r-1) times the number of maximal flags, by Thm 4.9.
            assert z == 0 and coeff==coeff[::-1] and coeff[0]==abs(mu[top])*(1<<a.bit_count())
            gam = []
            for j in range(d+1):
                gam.append(coeff[j]-sum(gam[i]*comb(r-1-2*i,j-i) for i in range(j)))
            assert all(x>=0 for x in gam)
            corners[a] = tuple(gam)
        rows = corners.copy()
        for i in range(n):
            for a in corners:
                if a>>i&1:
                    rows[a] = tuple(v-w for v,w in zip(rows[a],rows[a^(1<<i)]))
        assert all(v[0]==abs(mu[top]) for v in rows.values())
        rows = {a:tuple(v[:max(i for i,c in enumerate(v) if c)+1]) for a,v in rows.items()}
        for a,v in rows.items():
            ds,vm,vz,_ = root_data(v)
            if vm-vz != ds:
                print("FAILED",name,"marked count",q,"limiting mask",a,"gamma",v,
                      "sqf degree and variations",ds,vm,vz,flush=True)
                for power in range(32):
                    N=1<<power
                    ga=tuple(sum((rows[b][j] if j<len(rows[b]) else 0)*N**b.bit_count()
                                 for b in subs(a)) for j in range(d+1))
                    d2,s2,z2,_ = root_data(ga)
                    if s2-z2<d2:
                        print("FINITE",N,ga,"sqf degree and variations",d2,s2,z2,flush=True)
                        break
                return None
        allrows[r] = rows
        if q==n:
            ds = Counter(root_data(v)[:3] for v in rows.values())
            print(name,"all marked: rank",r,"rows",len(rows),"distinct",len(set(rows.values())),
                  "Sturm (sqf degree,V-,V0)",dict(ds),"cuts",certificate(rows.values()),
                  "\n  A_empty",rows[0],"\n  A_full ",rows[top],flush=True)
    print(name,"flat counts",dict(sorted(Counter(rank[f] for f in flats).items())),
          "all marking counts:",sum(map(len,allrows.values())),"coefficient rows",flush=True)
    solve.cache_clear()
    return allrows

byrank = defaultdict(list)
bycore = {}
for args in cores:
    result = compute(*args)
    if result is None:
        break
    bycore[args[0]] = result
    for r,rows in result.items():
        byrank[r].extend(rows.values())
else:
    for r,rows in sorted(byrank.items()):
        c = certificate(rows)
        print("combined rank",r,"rows",len(rows),"distinct",len(set(rows)),"cuts",c,flush=True)
        if not isinstance(c,tuple) or (c and " " in c[0]):
            for name,res in bycore.items():
                if r in res:
                    print(" ",name,certificate(res[r].values()),flush=True)
```
