```python
from functools import cache
from itertools import product
from math import comb, prod
from fractions import Fraction
import sympy as sp

def direct_binary():
    points = [8 | k for k in range(8)] + [16, 32, 64]
    spaces = {frozenset([0])}
    for v in points:
        spaces |= {s | frozenset(a ^ v for a in s) for s in spaces}
    flats = sorted((len(s).bit_length()-1,
                    sum(1 << i for i,v in enumerate(points) if v in s))
                   for s in spaces)
    ranks, masks = zip(*flats)
    lower = [[a for a in range(b) if masks[a] & ~masks[b] == 0]
             for b in range(len(flats))]
    mu = []
    H = []
    for b, rb in enumerate(ranks):
        col = {b: 1}
        for a in reversed(lower[b]):
            col[a] = -sum(v for c,v in col.items() if not masks[a] & ~masks[c])
        mu.append(col)
        if b == 0:
            H.append([1])
            continue
        hb = [0]*rb
        for a in lower[b]:
            d = rb-ranks[a]
            chi = [0]*(d+1)
            for c in lower[b]+[b]:
                if a in mu[c]:
                    chi[ranks[c]-ranks[a]] += (-1)**d * mu[c][a]
            assert sum(chi) == 0
            z = 0
            for i in range(d):
                z -= chi[i]
                for j,v in enumerate(H[a]):
                    hb[i+j] += z*v
            assert z == chi[d]
        H.append(hb)
    print("Independent reduced-kernel inversion, binary sparse rank 7:",
          len(flats), "flats; ascending H* =", H[-1], flush=True)
    return H[-1]

def field(q,n):
    pts = [v for v in product(range(q),repeat=n) if next((a for a in v if a),0)==1]
    full = (1<<len(pts))-1
    hyperplanes = {sum(1<<i for i,v in enumerate(pts)
                       if sum(a*b for a,b in zip(v,w)) % q == 0) for w in pts}
    spaces = {full}
    for h in hyperplanes:
        spaces |= {u & h for u in spaces}
    spaces = sorted(spaces, key=lambda x:(x.bit_count(),x))
    sizes = {(q**i-1)//(q-1):i for i in range(n+1)}
    dim = {u:sizes[u.bit_count()] for u in spaces}
    sub = {u:[v for v in spaces if not v & ~u] for u in spaces}
    @cache
    def span(s):
        return next(v for v in spaces if not s & ~v)
    bas = [1<<pts.index(tuple(int(i==j) for i in range(n))) for j in range(n)]
    params = [('sparse',bas[0],sum(bas[1:])),('dense',full^bas[0],bas[0])]
    return full,dim,sub,span,params

def selected(q,n,full,dim,sub,span,f,t,keep):
    K = 13-n
    w = ((1<<27)*prod((q**a-1)//(q-1) for a in range(1,14))).bit_length()
    X = 1<<w
    @cache
    def gauss(j,i):
        if i in (0,j):
            return 1
        return gauss(j-1,i-1)+q**i*gauss(j-1,i)
    @cache
    def weight(j,i,c,s):
        l = j-i
        return (gauss(j,i)*q**(l*c)*prod(q**l-q**h for h in range(s))
                if s<=l else 0)

    states = [(u,a) for u in sub[full] for a in sub[u] if span((f&u)|(t&a))==u]
    inner = {(u,a):[(v,b,dim[v]-dim[v&a],dim[v&a]-dim[b])
                    for v,b in states if not v&~u and not b&~a]
             for u,a in states}
    F,out = {},{}
    for j in range(K+1):
        for u,a in states:
            r = j+dim[u]
            if j and not keep and not f&u:
                continue
            if dim[u]-dim[a] > K-j:
                continue
            if not r:
                F[j,u,a] = 1
                continue
            C = [0]*(r+1)
            for v,b,c,s in inner[u,a]:
                for i in range(j-s+1):
                    d = r-i-dim[v]
                    if d and (i,v,b) in F:
                        C[d] += F[i,v,b]*weight(j,i,c,s)
            signed = [(d,(-1)**(d+1)*v) for d,v in enumerate(C) if v]
            val,rem = divmod(sum((v<<(w*(d+1)))-v for d,v in signed),X-1)
            assert rem == 0
            F[j,u,a] = val
            if u!=full or a!=full or r not in (7,9,11,13):
                continue
            hpack = val-sum(v<<(w*d) for d,v in signed)
            h = [(hpack>>(w*i))%(1<<w) for i in range(r)]
            assert hpack>>(w*r)==0 and h==h[::-1]
            g = []
            for i in range((r+1)//2):
                g.append(h[i]-sum(c*comb(r-1-2*l,i-l) for l,c in enumerate(g)))
            out[r] = (h,g)
    return out

h0 = direct_binary()
tvar = sp.symbols('t')
examples = {}
for q,n in [(3,3),(2,4)]:
    full,dim,sub,span,params = field(q,n)
    for name,f,t in params:
        for keep in (False,True):
            for r,(h,g) in selected(q,n,full,dim,sub,span,f,t,keep).items():
                if (q,name,keep,r)==(2,'sparse',False,7):
                    assert h==h0 and g==[21,1380,6442,1952]
                pol = sp.Poly.from_list(g[::-1],tvar,domain=sp.ZZ)
                boxes = [ab for ab,m in pol.intervals(eps=sp.Rational(1,1<<18))
                         if m==1 and ab[1]<0]
                assert len(boxes)==(r-1)//2
                examples[r,q,name,keep] = boxes
print("Exact root isolations for",len(examples),"extreme cases by uncompressed (j,U,T) recurrence.",flush=True)
for r in (7,9,11,13):
    d = (r-1)//2
    for fields in ((2,),(3,),(2,3)):
        rows = {k[1:]:v for k,v in examples.items() if k[0]==r and k[1] in fields}
        witness = None
        for i in range(d-1):
            left = min(rows,key=lambda k:rows[k][i+1][1])
            right = max(rows,key=lambda k:rows[k][i][0])
            lo,hi = rows[left][i+1][1],rows[right][i][0]
            if lo>=hi:
                continue
            for e in range(40):
                den = 1<<e
                x = sp.Rational(sp.floor(lo*den)+1,den)
                if x<hi and all(not (a<=x<=b) for k in (left,right) for a,b in rows[k]):
                    nl,nr = (sum(int(bool(b<x)) for a,b in rows[k]) for k in (left,right))
                    witness = (str(x),left,nl,right,nr)
                    break
            if witness:
                break
        if witness:
            print("No common strict separators: rank, field pool, (cut, case, #roots below, case, #roots below):",
                  r,fields,witness,flush=True)
```
