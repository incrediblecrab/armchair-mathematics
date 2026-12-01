```python
from math import comb, gcd
from itertools import accumulate
from time import monotonic
import sympy as S

def gamma_at_ranks(M, ranks):
    W, T = [1], [[1]]
    for r in range(1, max(ranks)+1):
        a = 1+(r-1)*M
        W = [v+a*w for v,w in zip([0]+W, W+[0])]
        diff = [0]*(r+1)
        h = [0]*r if r in ranks else None
        for k in range(r):
            if k == r-1 and h is None:
                continue
            d, w = r-k, W[k]
            for j,c in enumerate(T[k]):
                if c:
                    z = c*w
                    diff[j+1] += z
                    diff[j+d] -= z
                    if h is not None:
                        h[j] += z
        T.append(list(accumulate(diff[:-1])))
        if h is not None:
            h = [u+v for u,v in zip(h,T[-1])]
            assert h == h[::-1] and h[0] == W[0]
            g = []
            for j in range((r-1)//2+1):
                g.append(h[j]-sum(c*comb(r-1-2*i,j-i) for i,c in enumerate(g)))
            yield r, g

m,t,s = S.symbols("m t s")
for r,gg in gamma_at_ranks(S.Poly(m,m), {5,6,7,8}):
    G = sum(c.as_expr()*t**j for j,c in enumerate(gg))
    if r < 8:
        D = S.Poly(S.discriminant(G,t),m)
        iv = D.intervals(eps=S.Rational(1,10**8))
        cells = []
        for (a,b),mult in iv:
            if a==b:
                cells.append((str(a),mult))
            else:
                j = S.floor(1000*a)
                assert b < (j+1)/1000
                cells.append((f"({j}/1000,{j+1}/1000)",mult))
        print("rank",r,"all discriminant roots (ordered; multiplicity)",cells,flush=True)
    else:
        d = len(gg)-1
        polys = [gg[0].as_expr(), -128**d*G.subs(t,-S.Rational(5,128)),
                 64**d*G.subs(t,-S.Rational(19,64)), gg[-1].as_expr()]
        print("rank 8: degrees and minimum coefficients after m=3+s in",
              "Gamma(0), -128^3 Gamma(-5/128), 64^3 Gamma(-19/64), LC:")
        for f in polys:
            p = S.Poly(f.subs(m,3+s),s)
            print(p.degree(),min(p.all_coeffs()),flush=True)

def sign_at(f,p,b):
    v,shift = f[-1],0
    for c in reversed(f[:-1]):
        shift += b
        v = (c << shift)-p*v
    return (v>0)-(v<0)

def negative_count_certificate(f):
    content = gcd(*f)
    f = [c//content for c in f]
    d = len(f)-1
    assert min(f)>0
    # Change signs from 0 to -infinity. Use a coarse dyadic mesh far
    # below the bulk of the roots; keep every evaluation integral.
    lo = f[0].bit_length()-f[1].bit_length()-2
    hi = f[-2].bit_length()-f[-1].bit_length()+2
    cache = {}
    for refinement in (0,1,2):
        found, old = 0,1
        for e in range(lo,hi+1):
            bits = max(1,min(6,(d//max(1,abs(e))).bit_length()))+refinement
            b,sh = max(bits-e,0),max(e-bits,0)
            for j in range(1<<bits,2<<bits):
                p = j<<sh
                v2 = min(b,(p & -p).bit_length()-1)
                key = (p>>v2,b-v2)
                if key not in cache:
                    cache[key] = sign_at(f,*key)
                sg = cache[key]
                if sg and sg != old:
                    found,old = found+1,sg
                    if found==d-1:
                        assert old != (-1)**d
                        return d
    return None

start = monotonic()
for M,R in [(1,256),(3,256),(31,256),(1000,256),(10**6,192)]:
    ranks = {r for r in (101,112,128,144,160,176,192,208,224,240,256) if r<=R}
    done = []
    for r,g in gamma_at_ranks(M,ranks):
        count = negative_count_certificate(g)
        if count is None:
            print("MESH MISS (not a counterexample)",r,M,flush=True)
            P = S.Poly.from_list(g[::-1],t,domain=S.ZZ).primitive()[1]
            Q = P.sqf_part()
            intervals = Q.intervals(inf=-S.oo,sup=0)
            n = len(intervals)
            print("distinct negative root isolators",n,"square-free degree",Q.degree(),flush=True)
            if n < Q.degree():
                print("CANDIDATE r,m",r,M,"Gamma ascending",g,flush=True)
                chain = Q.sturm()
                def V(ss):
                    ss = [v for v in ss if v]
                    return sum(v!=w for v,w in zip(ss,ss[1:]))
                print("square-free Sturm V(-inf),V(0)",
                      V([S.sign(p.LC())*(-1)**p.degree() for p in chain]),
                      V([S.sign(p.TC()) for p in chain]),flush=True)
                raise SystemExit
        done.append(r)
        if r in (128,192,256):
            print("r,m,degree,certified negative roots",r,M,len(g)-1,
                  count if count is not None else n,flush=True)
    print("m",M,"certified ranks",done,"elapsed seconds",int(monotonic()-start),flush=True)
    if monotonic()-start > 195:
        break
```
