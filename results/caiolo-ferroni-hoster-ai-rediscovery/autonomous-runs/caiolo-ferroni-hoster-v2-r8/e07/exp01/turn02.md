```python
from math import comb, frexp, ldexp, gcd, isfinite
from fractions import Fraction
from collections import Counter, defaultdict
from functools import reduce
from itertools import groupby
import numpy as np
import sympy as sp

N, W = 60, 384
X = 1 << W
z = sp.Symbol("z")
C = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]

def gammas(k):
    def rank(a,b):
        return min(k, min(a,k-1)+b)
    rows = [[] for _ in range(N+1)]
    G = {}
    for a in range(N+1):
        for b in range(N-a+1):
            t = rank(a,b)
            if (a and rank(a-1,b)<t) or (b and rank(a,b-1)<t):
                continue
            r = a+b-t
            h = 1
            if r:
                buckets = [0]*r
                for i in range(a+1):
                    ci = C[a][i]
                    for j,u,v in rows[i]:
                        if j>b:
                            break
                        buckets[u] += ci*C[b][j]*v
                num = (-1)**r*((X-1) << (W*r))
                for u,v in enumerate(buckets):
                    d = r-u
                    num -= (-1)**d*((v << (W*(d+1)))-v)
                h,rem = divmod(num,X-1)
                assert not rem and h>0
                hs = [(h >> (W*j)) & (X-1) for j in range(r)]
                assert h >> (W*r) == 0 and hs == hs[::-1]
                gs = []
                for j in range((r-1)//2+1):
                    gs.append(hs[j]-sum(g*C[r-1-2*i][j-i] for i,g in enumerate(gs)))
                assert min(gs)>=0
                G[a,b] = gs
            rows[a].append((b,r,h))
    return G

def sign(p,t):
    a,b = t.as_integer_ratio()
    v,den = p[-1],1
    for c in p[-2::-1]:
        den *= b
        v = v*a+c*den
    return (v>0)-(v<0)

def poly(p):
    return sp.Poly.from_list(p[::-1],z,domain=sp.ZZ)

def isolate(p):
    # Floating point only proposes brackets. Disjoint exact sign changes
    # accounting for the entire degree are an exact isolation certificate.
    m = next(i for i,v in enumerate(p) if v)
    v = p[m:]
    zeros = [(Fraction(0),Fraction(0))]*m
    rr = np.roots([float(c) for c in reversed(v)])
    if all(isfinite(t.real) and t.real!=0 and abs(t.imag)<abs(t.real)*1e-6 for t in rr):
        iv = []
        for t in sorted(float(t.real) for t in rr):
            _,e = frexp(t)
            q = Fraction(2)**(e-24)
            center = round(ldexp(t,24-e))
            for width in (16,256,4096,65536):
                l,u = (center-width)*q,(center+width)*q
                if l*u>0 and sign(v,l)*sign(v,u)<0:
                    iv.append((l,u))
                    break
            else:
                break
        iv = sorted(iv+zeros)
        if len(iv)==len(p)-1 and all(iv[i][1]<=iv[i+1][0] for i in range(len(iv)-1)):
            return iv,False
    iv = []
    for (l,u),mult in poly(p).intervals():
        iv.extend([(Fraction(l),Fraction(u))]*mult)
    return iv,True

def interlace(ps,ivs):
    ss = list(ps)
    d = max(len(p)-1 for p in ps.values())
    if any(len(ivs[s])!=len(ps[s])-1 for s in ss):
        return "nonreal member",next(s for s in ss if len(ivs[s])!=len(ps[s])-1)
    if any(len(p)!=d+1 for p in ps.values()):
        return "degree drop",[(s,len(ps[s])-1) for s in ss if len(ps[s])!=d+1]
    weak = False
    joint = {}
    for j in range(d-1):
        L = max(ivs[s][j][0] for s in ss)
        U = min(ivs[s][j+1][1] for s in ss)
        if L>U:
            a = max(ss,key=lambda s:ivs[s][j][0])
            b = min(ss,key=lambda s:ivs[s][j+1][1])
            return "disjoint gaps",(j+1,a,b,U,L)
        if max(ivs[s][j][1] for s in ss)<min(ivs[s][j+1][0] for s in ss):
            continue
        for a in ss:
            l,u = ivs[a][j]
            if u<L:
                continue
            for b in ss:
                v,w = ivs[b][j+1]
                if v>U or u<v:
                    continue
                if a==b:
                    weak |= l==u==v==w
                    continue
                key = tuple(sorted((a,b)))
                if key not in joint:
                    ordered = sp.polys.polytools.intervals([poly(ps[s]) for s in key])
                    J = {s:[] for s in key}
                    for ix,(_,counts) in enumerate(ordered):
                        for i,count in counts.items():
                            J[key[i]].extend([ix]*count)
                    joint[key] = J
                J = joint[key]
                if J[a][j]>J[b][j+1]:
                    return "disjoint gaps",(j+1,a,b)
                weak |= J[a][j]==J[b][j+1]
    return ("weak only" if weak else "strict"),None

def runs(seq):
    return [(v[0],v[-1]) for _,g in groupby(enumerate(seq),lambda t:t[1]-t[0])
            for v in [[x for _,x in g]]]

for k in (4,5,6):
    G = gammas(k)
    types,groups = Counter(),defaultdict(list)
    examples = {}
    fallback = 0
    for n in range(k+4,N+1):
        g0 = G[0,n]
        ps,ivs = {},{}
        for s in range(k-1,n-1):
            g1 = G[s,n-s]
            A,D = C[n][k-1],C[s][k-1]
            raw = [D*x+A*(y-x) for x,y in zip(g0,g1)]
            while raw and raw[-1]==0:
                raw.pop()
            assert raw,(k,n,s)
            fac = reduce(gcd,raw)
            p = ps[s] = [v//fac for v in raw]
            iv,f = isolate(p)
            fallback += f
            ivs[s] = iv
            assert all(l>=0 or u<=0 for l,u in iv)
            neg = sum(u<=0 and l<0 for l,u in iv)
            pos = sum(l>=0 and u>0 for l,u in iv)
            zero = sum(l==u==0 for l,u in iv)
            missing = len(p)-1-len(iv)
            assert missing>=0 and missing%2==0 and neg+pos+zero==len(iv)
            types[pos,zero,missing] += 1
            if missing and "nonreal" not in examples:
                P = poly(p)
                examples["nonreal"] = (n,s,p,iv,P.count_roots(-sp.oo,sp.oo))
            if pos and "positive" not in examples:
                examples["positive"] = (n,s,p)
        status,witness = interlace(ps,ivs)
        groups[status].append(n)
        if status=="disjoint gaps" and status not in examples:
            j,a,b,*rest = witness
            examples[status] = (n,j,a,ps[a],b,ps[b],rest)
        if status=="degree drop":
            examples.setdefault(status,(n,witness))
    print("k",k,"individual counts keyed by (positive, zero, nonreal) with multiplicity",
          dict(sorted(types.items())),flush=True)
    print("geometric common-interlacer status, inclusive n ranges",
          {s:runs(ns) for s,ns in groups.items()},"fallback isolations",fallback,flush=True)
    print("first witnesses (positive scaling to primitive integer coefficients, ascending)",
          examples,flush=True)
```
