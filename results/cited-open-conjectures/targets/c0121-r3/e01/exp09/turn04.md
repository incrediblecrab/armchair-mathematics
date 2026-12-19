```python
from collections import defaultdict
from itertools import product
from math import factorial
import sympy as S

a,b,c,d,h,e,f,x,y,z,w = S.symbols("a b c d h e f x y z w")
T = (a,b,c,d,h,e,f)
p35, p08, p27 = (1+b)/e, (1+d)/f, (a*c+b*d)/h
p26, p17 = (b+p27)/c, (d+p27)/a
p03, p37 = (a*p35+h)/b, (c+p35*p27)/b
arcs = ((1+p35*p26)/b, (1+p08*p17)/d, (p03+p08*p37)/d)

def laurent_terms(expr):
    out = {}
    for term in S.expand(expr).as_ordered_terms():
        powers = term.as_powers_dict()
        out[tuple(int(powers[g]) for g in T)] = int(term.as_coeff_Mul()[0])
    return out

def ptolemy_blocks(r,s,t):
    P = {(0,)*7: 1}
    for G,n in zip(map(laurent_terms,arcs),(r,s,t)):
        for _ in range(n):
            Q = defaultdict(int)
            for u,cu in P.items():
                for v,cv in G.items():
                    Q[tuple(i+j for i,j in zip(u,v))] += cu*cv
            P = Q
    blocks = defaultdict(dict)
    for (aa,bb,cc,dd,hh,ee,ff),coef in P.items():
        I,J = -ee,-ff
        m = I-aa
        assert m == J-cc
        blocks[I,J,m][bb+r+t,dd+s+t,hh-t+I+J] = coef
    return blocks

def poly(D, gens):
    return S.Poly.from_dict(D,gens,domain=S.ZZ)

def check(r,s,t):
    direct = ptolemy_blocks(r,s,t)
    N = r+s+t
    # E_m is a coefficient of a product of stable linear forms.
    source = S.Poly((w+x)**r*(w+y)**s*(w+z)**t,w,x,y,z)
    nonempty = nterms = 0
    for m in range(N+1):
        A,C = s+t-m,r+t-m
        pre = {(i+A,j+C,l):v for (u,i,j,l),v in source.terms()
               if u == N-m}
        assert min(min(key) for key in pre) >= 0
        pre = poly(pre,(x,y,z))
        for I,J in product(range(r+t+1),range(s+t+1)):
            L,K = s+t-J,r+t-I
            deriv = pre.diff((x,L),(y,K))
            target = direct.pop((I,J,m),{})
            if deriv.is_zero:
                assert not target
                continue
            scale = factorial(L)*factorial(K)
            F = {}
            for (p,q,l),v in deriv.terms():
                i,j = p+m-J,q+m-I
                assert min(i,j,l) >= 0 and i+j+l == m and v % scale == 0
                F[i,j,l] = v//scale
            F = poly(F,(x,y,z))
            H = S.Poly(F.as_expr().subs({x:x+z,y:y+z}),x,y,z)
            # K(b,d,h)=(1+b)^I(1+d)^J (bdh)^m H(1/d,1/b,1/h).
            # Simultaneous reciprocation takes all upper half-planes
            # to lower half-planes; H has real coefficients.
            rec = {(m-v,m-u,m-l):coef for (u,v,l),coef in H.terms()}
            block = poly(rec,(b,d,h))*S.Poly((1+b)**I*(1+d)**J,b,d,h)
            assert block.as_dict() == target, (r,s,t,I,J,m)
            nonempty += 1
            nterms += len(target)
            if (r,s,t,I,J,m) == (2,2,2,2,2,2):
                print("full competition at m=2: F =",F.as_expr(),
                      "; B=D=2 h-slice =",[target.get((2,2,k),0) for k in range(3)],
                      flush=True)
    assert not direct
    print((r,s,t),"stable-form blocks matching Ptolemy:",nonempty,
          "Laurent coefficients:",nterms,flush=True)

for powers in [(2,2,2),(1,3,2),(3,2,2)]:
    check(*powers)
```
