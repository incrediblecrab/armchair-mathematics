```python
from functools import cache
from fractions import Fraction
from math import comb, gcd
from itertools import product
import sympy as sp
from sympy.polys.rings import ring

def gamma_columns(q, k):
    # Columns multiply 1,n,L,I, respectively. All polynomial lists ascend in x.
    r = k + 3
    @cache
    def gauss(m, s):
        if not 0 <= s <= m: return 0
        if s == 0 or s == m: return 1
        return gauss(m-1,s-1) + q**s * gauss(m-1,s)

    def mon(c):
        return [(-1)**c * int(i == c) for i in range(r+1)]

    def subtract_W(h, v, gap, count):
        for i in range(r+1):
            h[i] -= (-1)**gap * count * sum(v[max(0,i-gap):i+1])

    # The upper interval at a point projection depends on its secant degree a.
    # It is affine in a: once the projection becomes a line it cannot be a point again.
    H = {}
    for d in (2,1,0):
        for j in reversed(range(k+1)):
            for a in ((0,1) if d == 0 else (0,)):
                h = mon(k+2-d-j)
                for e in range(d,3):
                    for l in range(j,k+1):
                        gap = e-d+l-j
                        if not gap: continue
                        mult = gauss(k-j,l-j) * q**((k-l)*(e-d))
                        if (d,e) == (0,1): mult *= a
                        subtract_W(h,H[e,l,a if e == 0 else 0],gap,mult)
                H[d,j,a] = h

    cols = [mon(r)] + [[0]*(r+1) for _ in range(3)]
    for d,j in product(range(3),range(k+1)):
        mult = gauss(k,j)*q**((k-j)*(d+1))
        v = H[d,j,0]
        subtract_W(cols[(1,2,0)[d]],v,d+j+1,mult)
        if d == 0:
            slope = [b-c for b,c in zip(H[d,j,1],v)]
            subtract_W(cols[3],slope,d+j+1,mult)
    ans = []
    for h in cols:
        assert h[r] == 0 and h[:r] == h[:r][::-1]
        g = []
        for i in range((r-1)//2+1):
            g.append(h[i]-sum(b*comb(r-1-2*j,i-j) for j,b in enumerate(g)))
        ans.append(tuple(g))
    return ans

R,Q = ring("q",sp.ZZ)
for k in (2,4):
    print("k =",k,"; gamma rows by coefficient; columns = 1,n,L,I")
    for row in zip(*gamma_columns(Q,k)):
        print([str(sp.factor(a.as_expr() if hasattr(a,"as_expr") else a)) for a in row])

def sturm(g):
    g = list(g)
    while g and not g[-1]: g.pop()
    if not g: raise ValueError("zero gamma")
    assert g[0] != 0
    seq = [g,[i*g[i] for i in range(1,len(g))]]
    while seq[-1]:
        a,b = seq[-2][:],seq[-1]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            lc = a[-1] * (1 if b[-1]>0 else -1)
            a = [z*abs(b[-1]) for z in a]
            for i,z in enumerate(b): a[i+shift] -= lc*z
            while a and not a[-1]: a.pop()
            if a:
                c = gcd(*a)
                a = [z//c for z in a]
        seq.append([-z for z in a])
    seq.pop()
    if len(seq[-1]) > 1:
        t = sp.Symbol("t")
        p = sp.Poly.from_list(g[::-1],t).sqf_part()
        return sturm([int(z) for z in p.clear_denoms(convert=True)[1].all_coeffs()[::-1]])
    def variations(vals):
        vals = [v for v in vals if v]
        return sum((a>0)!=(b>0) for a,b in zip(vals,vals[1:]))
    return len(g)-1, variations([p[-1]*(-1)**(len(p)-1) for p in seq]), variations([p[0] for p in seq])

def field(q):
    p = int(sp.factorint(q).popitem()[0])
    if q == p:
        return p, lambda a,b:(a+b)%p, lambda a,b:(a*b)%p
    assert q == p*p
    D = 1 if p==2 else next(d for d in range(2,p) if pow(d,(p-1)//2,p)==p-1)
    def add(a,b): return (a%p+b%p)%p + p*((a//p+b//p)%p)
    def mul(a,b):
        u,v,w,z = a%p,a//p,b%p,b//p
        return (u*w+D*v*z)%p + p*((u*z+v*w+(p==2)*v*z)%p)
    return p,add,mul

def experiment(q):
    p,add,mul = field(q)
    def mask(it): return sum(1 << (x*q+y) for x,y in it)
    vert = [mask((x,y) for y in range(q)) for x in range(q)]
    sl = [[mask((x,add(mul(m,x),b)) for x in range(q)) for b in range(q)] for m in range(q)]
    lines = vert + sum(sl,[])
    plane = (1 << (q*q))-1
    seen = {}
    def record(S,name):
        n = S.bit_count()
        if n<3: return
        sizes = [(S&l).bit_count() for l in lines]
        if max(sizes)==n: return
        sec = [s for s in sizes if s>=2]
        seen.setdefault((n,len(sec),sum(sec)),name)
    if q<=4:
        # Every spanning set can be moved by AGL(2,q) to contain this frame.
        frame = mask([(0,0),(0,1),(1,0)])
        free = plane^frame
        s = free
        while True:
            record(frame|s,("frame-mask",frame|s))
            if not s: break
            s = (s-1)&free
    dims = sorted({2,3,4,5,max(2,q//4),max(2,q//2),q-1,q} & set(range(2,q+1)))
    for a in dims:
        for b in dims:
            if a<=b: record(mask(product(range(a),range(b))),("grid",a,b))
    conic = mask((x,mul(x,x)) for x in range(q))
    for mode in ("parallel","pencil","tangents"):
        S = conic
        record(S,("conic",))
        for m in range(q):
            b = next(b for b in range(q) if add(b,mul(m,m))==0)
            S |= (vert[m] if mode=="parallel" else sl[m][0] if mode=="pencil" else sl[add(m,m)][b])
            record(S,(mode,m+1))
    if p<q:
        sub = mask(product(range(p),repeat=2))
        for mode,ids in (("remove",[x*q+y for x,y in product(range(p),repeat=2)]),
                         ("add",[i for i in range(q*q) if not (sub>>i)&1])):
            S = sub
            record(S,("subplane",))
            for j,i in enumerate(ids,1):
                S ^= 1<<i
                if j<=2*p or j in {len(ids)//4,len(ids)//2,len(ids)}:
                    record(S,("subplane-"+mode,j))
    print("q",q,"distinct spanning histograms",len(seen))
    for k in (2,4):
        rows = list(zip(*gamma_columns(q,k)))
        best = None
        counts = {}
        for hist,name in seen.items():
            g = [sum(a*b for a,b in zip(row,(1,*hist))) for row in rows]
            a,b,c = g[:3]
            if k==2:
                disc = b*b-4*a*c
                score = Fraction(disc,b*b)
            else:
                d = g[3]
                disc = b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*d*c*b*a
                score = Fraction(disc,b*b*c*c)
            sc = sturm(g)
            counts[sc] = counts.get(sc,0)+1
            if sc[0] != sc[1]-sc[2] or min(g)<=0:
                print("INSPECT",q,k,hist,name,g,disc,sc,flush=True)
            if best is None or score<best[0]: best = (score,hist,name,g,disc)
        print(" k",k,"(sqfree degree,V(-inf),V(0))",counts,
              "min normalized discriminant",str(best[0]),"at",best[1:3])
        if q in (2,61): print("  gamma",best[3],"disc",best[4])

for q in (2,3,4,5,7,9,11,13,17,19,23,25,31,41,49,61):
    experiment(q)
```
