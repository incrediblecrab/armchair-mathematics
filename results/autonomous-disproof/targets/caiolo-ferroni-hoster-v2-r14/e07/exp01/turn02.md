```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product, combinations
from math import comb, gcd, factorial
from random import Random

W = 192
B = 1 << W
assert (1 << 32)*factorial(32) < B
seed = 73040304
rng = Random(seed)

@cache
def rank(a,b,c):
    return min(4,a+b+c,2+b+c,3+c)

@cache
def nullity(a,b,c):
    r = rank(a,b,c)
    if ((a and rank(a-1,b,c)<r) or (b and rank(a,b-1,c)<r)
        or (c and rank(a,b,c-1)<r)):
        return -1
    return a+b+c-r

@cache
def orbit(a,b,c):
    q = nullity(a,b,c)
    assert q >= 0
    if a+b+c == 0:
        return 1
    by_gap = [0]*(q+1)
    for i in range(a+1):
        for j in range(b+1):
            m = comb(a,i)*comb(b,j)
            for k in range(c+1):
                u = nullity(i,j,k)
                if u >= 0 and (i,j,k)!=(a,b,c):
                    assert u < q
                    by_gap[q-u] += m*comb(c,k)*orbit(i,j,k)
    v = sum((-1)**d * ((s << (W*(d+1)))-s)
            for d,s in enumerate(by_gap) if s)
    t,rem = divmod(v,B-1)
    assert not rem
    return (-1)**q * (1 << (W*q)) - t

def to_h(g,D):
    return tuple(sum(t*comb(D-2*i,j-i) for i,t in enumerate(g)
                     if 0 <= j-i <= D-2*i) for j in range(D+1))

@cache
def model(n,l,p):
    a,b = l,p-l if p else 0
    c = n-a-b
    assert min(a,b,c)>=0 and nullity(a,b,c)==n-4
    v = orbit(a,b,c)
    D = n-5
    h = tuple((v>>(W*j))&(B-1) for j in range(D+1))
    assert v>>(W*(D+1))==0 and h==h[::-1]
    g = []
    for j in range(D//2+1):
        g.append(h[j]-sum(t*comb(D-2*i,j-i) for i,t in enumerate(g)))
    assert to_h(g,D)==h
    return tuple(g)

@cache
def correction(n,l,p):
    g,u = model(n,l,p),model(n,0,0)
    if l and p:
        a,b = model(n,l,0),model(n,0,p)
        return tuple(v-i-j+k for v,i,j,k in zip(g,a,b,u))
    return tuple(v-i for v,i in zip(g,u))

def geometry(q):
    if q==3:
        add = [[(i+j)%3 for j in range(q)] for i in range(q)]
        mul = [[i*j%3 for j in range(q)] for i in range(q)]
        neg = [0,2,1]
    else:
        add = [[i^j for j in range(q)] for i in range(q)]
        mul = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
        neg = list(range(q))
    inv = [0]+[mul[i].index(1) for i in range(1,q)]
    pts = [v for v in product(range(q),repeat=4)
           if next((x for x in v if x),0)==1]
    def orth(u,v):
        s = 0
        for a,b in zip(u,v):
            s = add[s][mul[a][b]]
        return not s
    planes = [sum(1<<i for i,v in enumerate(pts) if orth(u,v)) for u in pts]
    lines = sorted({a&b for a,b in combinations(planes,2)})
    inc = [[i for i,l in enumerate(lines) if l&p==l] for p in planes]
    assert len(pts)==(q+1)*(q*q+1) and len(lines)==(q*q+1)*(q*q+q+1)
    assert all(len(js)==q*q+q+1 for js in inc)
    return pts,planes,lines,inc,(add,mul,neg,inv)

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def restriction(geo,q,n,trial):
    _,planes,lines,_,_ = geo
    axis = lines[0]
    wings = [list(bits(p^axis)) for p in planes if p&axis==axis]
    rng.shuffle(wings)
    k = rng.randint(2,q)
    for wing in wings:
        rng.shuffle(wing)
    on,off = sum(wings[:k],[]),sum(wings[k:],[])
    if trial%3:
        rng.shuffle(on)
    rng.shuffle(off)
    spine = rng.sample(list(bits(axis)),rng.randint(3,q+1))
    count = n-len(spine)
    hi,lo = min(len(on),count),max(0,count-len(off))
    take = hi-rng.randint(0,min(hi-lo,(0,2,5,q*q)[trial%4]))
    return sum(1<<i for i in spine+on[:take]+off[:count-take])

def inventory(geo,E):
    _,planes,lines,inc,_ = geo
    ps = [(p&E).bit_count() for p in planes]
    if max(ps)>E.bit_count()-2:
        return None
    ls = [(l&E).bit_count() for l in lines]
    lc = Counter(s for s in ls if s>=3)
    pc,mc = Counter(),Counter()
    sizes = [set() for _ in lines]
    for s,js in zip(ps,inc):
        if s<4 or any(ls[j]>=s-1 for j in js):
            continue
        pc[s] += 1
        for j in js:
            if ls[j]>=3:
                mc[ls[j],s] += 1
                sizes[j].add(s)
    return lc,pc,mc,sum(len(v)>=2 for v in sizes)

def expansion(n,data):
    lc,pc,mc,_ = data
    g = list(model(n,0,0))
    mixed = [0]*len(g)
    terms = [((l,0),m) for l,m in lc.items()]
    terms.extend(((0,p),m) for p,m in pc.items())
    terms.extend(mc.items())
    for (l,p),m in terms:
        for i,v in enumerate(correction(n,l,p)):
            g[i] += m*v
            if l and p:
                mixed[i] += m*v
    return tuple(g),tuple(mixed)

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [v//d for v in p]

def variations(values):
    s = [v>0 for v in values if v]
    return sum(a!=b for a,b in zip(s,s[1:]))

@cache
def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        r = a[:]
        while len(r)>=len(b):
            shift = len(r)-len(b)
            c,t = abs(b[-1]),r[-1]*(1 if b[-1]>0 else -1)
            r = [c*v for v in r]
            for i,v in enumerate(b):
                r[i+shift] -= t*v
            while r and not r[-1]:
                r.pop()
        a,b = b,primitive([-v for v in r])
    vm = variations([p[-1]*(-1)**(len(p)-1) for p in seq])
    vz = variations([p[0] for p in seq])
    count = vm-vz
    if len(seq[-1])>1:
        import sympy as sp
        f = sp.Poly.from_list(list(reversed(g)),sp.Symbol("z"))
        count = sum(m*sturm(tuple(map(int,reversed(h.all_coeffs()))))[2]
                    for h,m in f.sqf_list()[1])
    return vm,vz,count

def direct(geo,E):
    pts,_,_,_,(add,mul,neg,inv) = geo
    cols = [pts[i] for i in bits(E)]
    full = (1<<len(cols))-1
    def rk(mask):
        basis = {}
        for i in bits(mask):
            v = list(cols[i])
            for j in range(4):
                if not v[j]:
                    continue
                if j not in basis:
                    basis[j] = [mul[inv[v[j]]][a] for a in v]
                    break
                t = neg[v[j]]
                v = [add[a][mul[t][b]] for a,b in zip(v,basis[j])]
        return len(basis)
    pr = [rk(s) for s in range(full+1)]
    dr = [s.bit_count()-pr[full]+pr[full^s] for s in range(full+1)]
    flats = [s for s in range(full+1)
             if all(dr[s|(1<<i)]>dr[s] for i in bits(full^s))]
    assert flats[0]==0 and flats[-1]==full
    H = {full:[1]}
    for s in reversed(flats[:-1]):
        mu = {s:1}
        h = [0]*(dr[full]-dr[s])
        for u in flats:
            if u==s or u&s!=s:
                continue
            d = dr[u]-dr[s]
            coeff = [0]*d
            diff = u^s
            t = (diff-1)&diff
            while True:
                w = s|t
                if w in mu:
                    coeff[dr[w]-dr[s]] += mu[w]
                if not t:
                    break
                t = (t-1)&diff
            mu[u] = -sum(coeff)
            acc = 0
            for j,v in enumerate(coeff):
                acc -= v
                k = (-1)**d*acc
                for i,b in enumerate(H[u]):
                    h[i+j] += k*b
        H[s] = h
    return len(flats),tuple(H[0])

def main():
    print("seed",seed,flush=True)
    for q in (3,4):
        geo = geometry(q)
        seen = set()
        totals = Counter()
        minimum = None
        for n in range(12,33):
            counts = Counter()
            spectra = set()
            for trial in range(96):
                E = restriction(geo,q,n,trial)
                if E in seen:
                    continue
                seen.add(E)
                data = inventory(geo,E)
                if data is None or not data[3]:
                    continue
                g,mixed = expansion(n,data)
                assert g[0]>0 and all(v>=0 for v in g)
                vm,vz,neg = sturm(g)
                d = max(i for i,v in enumerate(g) if v)
                if neg!=d:
                    print("CANDIDATE",q,n,[geo[0][i] for i in bits(E)],
                          "inventory",data,"gamma",g,"Sturm",(vm,vz,neg),flush=True)
                    if n<=14:
                        print("direct",direct(geo,E),flush=True)
                    return
                counts["passed"] += 1
                counts["simple negative roots"] += vm-vz==d
                counts["full degree"] += d==(n-5)//2
                counts["nonzero mixed"] += any(mixed)
                spectra.add(g)
                if n==12 and counts["passed"]==1:
                    nf,h = direct(geo,E)
                    assert to_h(g,n-5)==h
                    print("REFERENCE",q,n,"points",[geo[0][i] for i in bits(E)],
                          "lines",dict(data[0]),"planes",dict(data[1]),
                          "incidences",dict(data[2]),"heterogeneous lines",data[3],
                          "mixed gamma",mixed,"gamma",g,"H",h,
                          "dual flats",nf,"Sturm variations",(vm,vz),flush=True)
                for i in range(1,d):
                    num = g[i]**2*i*(d-i)
                    den = g[i-1]*g[i+1]*(i+1)*(d-i+1)
                    if den and (minimum is None or num*minimum[1]<minimum[0]*den):
                        minimum = num,den,n,i,E
            counts["distinct gamma"] = len(spectra)
            totals.update(counts)
            print("q,n,passed,distinct,full,mixed",q,n,counts["passed"],len(spectra),
                  counts["full degree"],counts["nonzero mixed"],flush=True)
        a,b,n,i,E = minimum
        print("TOTAL",q,dict(totals),"min normalized Newton ratio",Fraction(a,b),
              "at n,i,mask",n,i,hex(E),flush=True)
    print("model cache",model.cache_info(),"orbit cache",orbit.cache_info(),flush=True)

main()
```
