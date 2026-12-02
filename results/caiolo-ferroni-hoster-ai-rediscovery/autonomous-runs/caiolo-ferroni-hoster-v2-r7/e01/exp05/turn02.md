```python
from itertools import product
from math import comb, prod
from functools import cache
import sympy as S

@cache
def pg(d,q,i,j):
    a = j-i
    return (prod(q**(d-i)-q**h for h in range(a)) //
            prod(q**a-q**h for h in range(a)))

@cache
def associated(n,k):
    if n == 0:
        return int(k == 0)
    if k <= 0 or n < 2*k:
        return 0
    return k*associated(n-1,k)+(n-1)*associated(n-2,k-1)

def partitions(N,b):
    # Choose the points in nonsingleton blocks, then partition those points.
    return sum(comb(N,t)*associated(t,t-b) for t in range(b,2*b+1))

def table(d,f):
    return [[f(i,j) if j>=i else 0 for j in range(d+1)] for i in range(d+1)]

def gamma(r,tables):
    states = sorted((p for p in product(*(range(len(t)) for t in tables))
                     if sum(p)<r),key=sum,reverse=True)
    H = {}
    # B=(zeta^rev)^sgn, K=(chi^rev)^sgn, so BK=zeta^sgn.
    # A=B*(-bar K)=(xB-zeta^sgn)/(x-1); solve A H*=B for the top column.
    for p in states:
        d = r-sum(p)
        h = [(-1)**(d+1)]*d
        for z,hz in H.items():
            w = prod(t[i][j] for t,i,j in zip(tables,p,z))
            if not w:
                continue
            e = sum(z)-sum(p)
            w *= (-1)**(e+1)
            for a,c in enumerate(hz):
                for b in range(e+1):
                    h[a+b] += w*c
        H[p] = h
    h = H[(0,)*len(tables)].copy()
    g = []
    for a in range((r-1)//2+1):
        c = h[a]
        g.append(c)
        for b in range(r-2*a):
            h[a+b] -= c*comb(r-1-2*a,b)
    assert not any(h)
    return g

def two(kind,q,v):
    t = table(4,lambda i,j:pg(4,q,i,j))
    if kind=="PG+PG":
        return gamma(6,[t,table(4,lambda i,j:pg(4,v,i,j))])
    return gamma(7,[t,table(4,lambda i,j:1 if j==4 else comb(v-i,j-i))])

def three(m):
    u = 3**m
    return gamma(7,[table(6,lambda i,j:comb(u*u-i,j-i)),
                    table(6,lambda i,j:partitions(u-i,j-i)),
                    table(6,lambda i,j:pg(2*m,3,i,j))])

def disc(g):
    if len(g)==3:
        a,b,c = g
        return b*b-4*a*c
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def stats(p):
    cs = p.coeffs()
    return p.degree_list(),len(cs),sum(1 for c in cs if c<0),min(cs)

X,Y = S.symbols("X Y")
one = S.Poly(1,X,Y,domain=S.QQ)
def basis(var,n):
    t = S.Poly(var,X,Y,domain=S.QQ)
    B = [one]
    for i in range(n):
        B.append((B[-1]*(t-i)).mul_ground(S.Rational(1,i+1)))
    return B

def interp(values,B):
    p = one*0
    for b in B:
        p += b*values[0]
        values = [v-u for u,v in zip(values,values[1:])]
    return p

def sign_chart(p):
    # Primitive integer Sturm sequence. Positive rescaling preserves variations.
    a = p.clear_denoms(convert=True)[1].primitive()[1]
    b = a.diff()
    seq = [a]
    while not b.is_zero:
        seq.append(b)
        rem = -a.prem(b if b.LC()>0 else -b)
        a,b = b,rem.primitive()[1] if not rem.is_zero else rem
    def variations(vals):
        sig = [S.sign(v) for v in vals if v]
        return sum(1 for a,b in zip(sig,sig[1:]) if a!=b)
    return variations([p.eval(0) for p in seq]),variations([p.LC() for p in seq])

for kind,start,dy in [("PG+PG",2,6),("PG+U",4,3)]:
    grid = [[two(kind,2+i,start+j) for j in range(dy+1)] for i in range(7)]
    bx,by = basis(X,6),basis(Y,dy)
    G = [interp([interp([g[k] for g in row],by) for row in grid],bx)
         for k in range(len(grid[0][0]))]
    D = disc(G)
    for q,v in [(11,17),(31,64)]:
        assert [p.eval({X:q-2,Y:v-start}) for p in G] == two(kind,q,v)
    print(kind,"shifts 2,",start,"base gamma, D:",grid[0][0],D.eval({X:0,Y:0}))
    print("D: (degrees, #terms, #negative, min coefficient)",stats(D),flush=True)
    if any(c<0 for c in D.coeffs()):
        charts = [S.Poly(D.as_expr().subs(Y,X+Y),X,Y,domain=S.QQ),
                  S.Poly(D.as_expr().subs(X,X+Y),X,Y,domain=S.QQ)]
        print("ordered wedges:",[stats(p) for p in charts],flush=True)
        if any(c<0 for p in charts for c in p.coeffs()):
            for q in (2,3,4,5,7,8,9,16,31,64,256,1024,65536):
                p = D.eval(X,q-2)
                roots = [] if min(p.coeffs())>=0 and p.eval(0)>0 else p.intervals(
                    eps=S.Rational(1,32),inf=0)
                print("q, sign at shifted origin, nonnegative Y root intervals:",
                      q,S.sign(p.eval(0)),roots)
    print(flush=True)

# Degree <=12 for each gamma coefficient, so 13 actual matroids suffice
# to recover the degree <=48 discriminant, without using formal field sizes.
ms = list(range(3,16))
nodes = [3**m-27 for m in ms]
samples = [three(m) for m in ms]
t = S.Poly(X,X,domain=S.QQ)
def newton(vals):
    vals = list(map(S.Integer,vals))
    result,weight = t*0,t**0
    for d,node in enumerate(nodes):
        result += weight.mul_ground(vals[0])
        weight *= t-node
        vals = [(vals[i+1]-vals[i])/(nodes[i+d+1]-nodes[i])
                for i in range(len(vals)-1)]
    return result

G = [newton([g[k] for g in samples]) for k in range(4)]
D = disc(G)
for m in (16,20):
    assert [p.eval(3**m-27) for p in G] == three(m)
print("Boolean+partition+PG, X=u-27: m=3 gamma, D:",samples[0],D.eval(0))
print("gamma degrees:",[p.degree() for p in G],"D stats:",stats(D),flush=True)
v0,vi = sign_chart(D)
print("Sturm variations at 0 and +infinity:",v0,vi,flush=True)
if v0!=vi:
    roots = D.intervals(eps=S.Rational(1,32),inf=0)
    print("nonnegative shifted root intervals:",roots)
    bound = max([hi for ((lo,hi),mult) in roots]+[0])
    m = 3
    while True:
        z = 3**m-27
        print("m, discriminant sign:",m,S.sign(D.eval(z)))
        if D.eval(z)<0:
            print("COUNTEREXAMPLE m, gamma, D:",m,three(m),D.eval(z))
            break
        if z>bound:
            break
        m += 1
```
