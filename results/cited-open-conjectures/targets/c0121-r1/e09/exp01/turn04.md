```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod
import sympy as sp

# Ferrers permanent with entry y_j on a hit and x_i on a miss.
# Identify row variables by type U,W,H,T and column variables by A,O,B.
def hit(i,j):
    return (i in (0,1) and j in (5,6)) or (i==2 and j==6)

def ferrers(u,w,t,h,a,b):
    rows = (0,)*u+(1,)*w+(2,)*h+(3,)*t
    K = len(rows)-a-b
    cols = (4,)*a+(5,)*K+(6,)*b
    P = {(0,)*7:1}
    for n,(i,j) in enumerate(zip(rows,cols),1):
        if not hit(i,j):
            k = sum(hit(l,j) for l in rows[:n-1])
            active = {l for l in rows[:n-1] if hit(l,j)} | {4,5,6}
            outside,inside = i,j
        else:
            k = sum(not hit(i,l) for l in cols[:n-1])
            active = {0,1,2,3} | {l for l in cols[:n-1] if not hit(i,l)}
            outside,inside = j,i
        # Permanent insertion: outside * ((n-k)*P + inside*sum(active partials of P)).
        Q = Counter()
        for ex,c in P.items():
            z = list(ex)
            z[outside] += 1
            Q[tuple(z)] += (n-k)*c
            for l in active:
                if ex[l]:
                    zz = z.copy()
                    zz[l] -= 1
                    zz[inside] += 1
                    Q[tuple(zz)] += ex[l]*c
        P = Q
    per = Counter()
    for ex,c in P.items():
        per[sum(ex[4:]),ex[1]] += c
    norm = factorial(a)*factorial(b)*factorial(K)
    assert all(c%norm==0 for c in per.values())
    return {k:c//norm for k,c in per.items()}

def direct_color(u,w,t,h):
    kinds = (0,)*u+(1,)*w+(2,)*h+(3,)*t
    G = {}
    for cols in product((4,5,6),repeat=len(kinds)):
        key = cols.count(4),cols.count(6)
        J = sum(hit(i,j) for i,j in zip(kinds,cols))
        m = sum(i==1 and j==4 for i,j in zip(kinds,cols))
        G.setdefault(key,Counter())[J,m] += 1
    return G

boards = 0
for u,w,t,h in product(range(7),repeat=4):
    if u+w+t+h<=6:
        for (a,b),g in direct_color(u,w,t,h).items():
            assert ferrers(u,w,t,h,a,b)==g
            boards += 1
print("exact Ferrers insertion checks vs labeled colorings:",boards,flush=True)

A,B,C,D,E,F = x = sp.symbols("A B C D E F")
seed = dict(zip(((0,2),(2,4),(4,6),(0,6),(0,4),(6,8)),x))
target = ((1,5),(5,7),(1,7),(0,7),(1,3),(3,5))
@cache
def p(i,j):
    if j-i in (1,8):
        return sp.Integer(1)
    if (i,j) in seed:
        return seed[i,j]
    for (l,r),z in seed.items():
        if i<l<j<r or l<i<r<j:
            g,h,k,m = sorted((i,j,l,r))
            return sp.cancel((p(g,h)*p(k,m)+p(g,m)*p(h,k))/z)
    raise AssertionError((i,j))
frac = [sp.fraction(p(*ij)) for ij in target]
den = [sp.Poly(d,*x).monoms()[0] for _,d in frac]
factors = [sp.Poly(n,A,B,C,F,D,E).terms() for n,_ in frac]

# Independent ABCF extraction: one integer per ABCF key packs the ENTIRE
# bivariate D,E polynomial, with a proved no-carry bound.
def ptolemy_bivariate(ns,abcF):
    bits = prod(sum(int(c) for _,c in f)**n for n,f in zip(ns,factors)).bit_length()
    stride = 1+sum(n*max(v[-1] for v,_ in f) for n,f in zip(ns,factors))
    rad = 1<<bits
    P = {(0,0,0,0):1}
    a,b,c,f = abcF
    for n,terms in zip(ns,factors):
        small = [(aa,bb,cc,ff,bits*(stride*d+q),int(y))
                 for (aa,bb,cc,ff,d,q),y in terms]
        for _ in range(n):
            Q = {}
            for (i,j,k,l),v in P.items():
                for aa,bb,cc,ff,shift,y in small:
                    ii,jj,kk,ll = i+aa,j+bb,k+cc,l+ff
                    if ii<=a and jj<=b and kk<=c and ll<=f:
                        key = ii,jj,kk,ll
                        Q[key] = Q.get(key,0)+((v*y)<<shift)
            P = Q
    v = P.get(abcF,0)
    out = {}
    for j in range((v.bit_length()+bits-1)//bits):
        val = (v>>(j*bits))&(rad-1)
        if val:
            out[divmod(j,stride)] = val
    return out

def mixed_check(ns,abcF):
    u,v,w,s,t,h = ns
    a,b,c,f = abcF
    K = u+w+t+h-a-b
    J = u+w+h+v-f-c
    T = 2*(u+w+h)+v+t-a-b-c
    S = s+v+w-f
    G = sp.Poly(sum(z*E**m for (j,m),z in ferrers(u,w,t,h,a,b).items() if j==J),E)
    r = J-w+f
    # [s^f](1+s)^v G(1+E(1+s)) is the following ordinary derivative.
    H = sp.Poly(sp.cancel(E**(K+f-v)*(1+E)**r *
                         sp.diff(E**v*G.as_expr().subs(E,1+E),E,f)/factorial(f)),E)
    def rr(P):
        return all(g.count_roots(-sp.oo,0)==g.degree() for g,_ in P.sqf_list()[1])
    assert rr(G) and rr(H)
    found = ptolemy_bivariate(ns,abcF)
    expected = {(T-q+j,q):int(z)*comb(S,j) for (q,),z in H.terms() for j in range(S+1)}
    assert expected==found
    best = None
    dshift = [sum(n*z[i] for n,z in zip(ns,den)) for i in range(6)]
    for d in sorted({i for i,q in found}):
        row = {q:z for (i,q),z in found.items() if i==d}
        assert rr(sp.Poly.from_dict({(q,):z for q,z in row.items()},E))
        assert len(row)==max(row)-min(row)+1
        for q in range(min(row)+1,max(row)):
            L,M,R = (row[j] for j in (q-1,q,q+1))
            ratio = Fraction(M*M,L*R)
            pt = tuple(i-j for i,j in zip((a,b,c,d,q,f),dshift))
            if best is None or ratio<best[0]:
                best = ratio,pt,(L,M,R)
    print("powers",ns,"ABCF",abcF,"J,K,T,S,r",(J,K,T,S,r),
          "G ascending",list(reversed(G.all_coeffs())),
          "Ptolemy coefficients",len(found),"full RR rows",len({d for d,q in found}),
          "minimum ratio/Laurent point/triple",best,flush=True)

mixed_check((2,3,5,4,2,1),(7,2,8,1))
mixed_check((7,5,6,9,3,4),(8,5,8,3))
```
