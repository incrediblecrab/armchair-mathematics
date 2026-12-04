```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import comb
from time import monotonic
import sympy as sp

start = monotonic()
S = ("03","36","06","02","35","68")
D = ("15","17","18","24","25","57")
G = (1,2,3,1,2,3)
U = tuple(256**i for i in reversed(range(6)))
bias = 128*sum(U)

def coord(e,i):
    return ((e+bias)//U[i])%256-128

def unpack(e):
    return tuple(coord(e,i) for i in range(6))

def mul(f,g):
    h = defaultdict(int)
    for d,w in g.items():
        for e,v in f.items():
            h[e+d] += w*v
    return dict(h)

def factors(seed):
    chords = [tuple(map(int,s)) for s in seed]
    @cache
    def p(i,j):
        if j==i+1 or (i,j)==(0,8):
            return {0:1}
        if (i,j) in chords:
            return {U[chords.index((i,j))]:1}
        for t,(k,l) in enumerate(chords):
            if k<i<l<j or i<k<j<l:
                a,b,c,d = sorted((i,j,k,l))
                h = defaultdict(int)
                for f in (mul(p(a,b),p(c,d)),mul(p(a,d),p(b,c))):
                    for e,v in f.items():
                        h[e-U[t]] += v
                return dict(h)
        raise ValueError((i,j))
    return [p(*map(int,s)) for s in D]

def product(F,powers):
    f = {0:1}
    for g,n in sorted(zip(F,powers),key=lambda gn:len(gn[0])):
        for _ in range(n):
            f = mul(f,g)
    return f

# Numerator = monomial(P)*(1+monomial(d)); all d are positive packed keys.
exchange = {2:(U[1],U[0]+U[5]-U[1]),3:(0,U[0]),4:(0,U[1])}
replacements = {2:"38",3:"13",4:"46"}

def flip(f,i):
    P,d = exchange[i]
    layers = defaultdict(dict)
    for e,w in f.items():
        layers[coord(e,i)][e] = w
    result = {}
    for k,H in layers.items():
        if k<0:
            for _ in range(-k):
                Q = {}
                for e in sorted(H):
                    v = H[e]-Q.get(e-d,0)
                    assert v>=0
                    if v:
                        assert e+d in H, "nonzero remainder"
                        Q[e] = v
                H = Q
        elif k>0:
            H = mul(H,{j*d:comb(k,j) for j in range(k+1)})
        shift = k*(P-2*U[i])
        result.update((e+shift,w) for e,w in H.items())
    return result

def scan(f,dirs):
    records = []
    for i in dirs:
        u = U[i]
        n = 0
        bn,bd = 0,0
        for e,L in f.items():
            R = f.get(e+2*u,0)
            if not R:
                continue
            n += 1
            M = f.get(e+u,0)
            t,s = M*M,L*R
            if bd==0 or t*bd<bn*s:
                bn,bd,center,triple = t,s,e+u,(L,M,R)
        if n:
            records.append((i,n,str(Fraction(bn,bd)),unpack(center),triple))
        else:
            records.append((i,0,None,None,None))
    return records

oldF = factors(S)
oldG = product(oldF,G)
print("Old G terms:",len(oldG),flush=True)
for J in [(2,),(3,2),(3,4)]:
    seed = tuple(replacements[i] if i in J else v for i,v in enumerate(S))
    F = factors(seed)
    symbols = sp.symbols("a b c x y z")
    def expr(f):
        return sp.factor(sum(w*sp.prod(v**h for v,h in zip(symbols,unpack(e))) for e,w in f.items()))
    print("seed",seed,"factors in order",D,flush=True)
    for s,f in zip(D,F):
        print(s,expr(f))
    transformed = oldG
    for i in J:
        transformed = flip(transformed,i)
    direct = product(F,G)
    assert transformed == direct
    print("G terms",len(direct),"all axes: (index,count,min ratio,center,triple)",scan(direct,range(6)),flush=True)
    print("elapsed",round(monotonic()-start,2),flush=True)
```
