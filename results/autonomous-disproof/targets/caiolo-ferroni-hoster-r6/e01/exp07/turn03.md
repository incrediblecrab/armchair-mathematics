```python
from functools import cache
from math import comb, factorial
import sympy as S

W = [(1,), (1,1), (1,2,1), (1,3,3,1), (3,8,6,0,1), (30,100,110,36,5,1)]
r = (0,1,2,3,3,4)
z = S.Symbol("z")

@cache
def gamma(q):
    G = [[1]]
    for i in range(1,10):
        p = G[-1]
        G.append([1]+[p[a-1]+q**a*p[a] for a in range(1,i)]+[1])
    P = {}
    for i in range(10):
        for t,row in enumerate(W):
            h = [0]*max(1,i+r[t])
            h[0] = q**comb(i,2)*row[0]
            for a in range(i+1):
                m = G[i][a]*q**comb(i-a,2)
                for s,w in enumerate(row):
                    d = i-a+r[t]-r[s]
                    if w and d >= 2:
                        for j,c in enumerate(P[a,s]):
                            v = m*w*c
                            for b in range(1,d):
                                h[j+b] += v
            assert h == h[::-1]
            P[i,t] = h
    h = P[9,5][:]
    g = []
    for k in range(7):
        g.append(h[k])
        for j in range(13-2*k):
            h[j+k] -= g[k]*comb(12-2*k,j)
    assert not any(h) and g[0] == 30*q**36
    return tuple(g)

def interpolate(v):
    # Exact power coefficients in y from evaluations at y=0,...,D.
    v = list(v)
    a = []
    while any(v):
        c,rem = divmod(v[0],factorial(len(a)))
        assert rem == 0
        a.append(c)
        v = [j-i for i,j in zip(v,v[1:])]
    p = [a.pop()] if a else [0]
    while a:
        k = len(a)-1
        p = [a.pop()-k*p[0]]+[p[j-1]-k*p[j] for j in range(1,len(p))]+[p[-1]]
    return p

def evalp(p,y):
    v = 0
    for c in reversed(p):
        v = v*y+c
    return v

def signed_psc(g,k):
    f = list(reversed(g))
    df = [(6-i)*f[i] for i in range(6)]
    n = 2*k-1
    A = [([0]*j+c+[0]*n)[:n]
         for c,m in ((f,k-1),(df,k)) for j in range(m)]
    sign,prev = (-1)**comb(k,2),1
    for j in range(n-1):
        if A[j][j] == 0:
            s = next((s for s in range(j+1,n) if A[s][j]),None)
            if s is None:
                return 0
            A[s],A[j] = A[j],A[s]
            sign = -sign
        pivot = A[j][j]
        for s in range(j+1,n):
            for t in range(j+1,n):
                A[s][t],rem = divmod(pivot*A[s][t]-A[s][j]*A[j][t],prev)
                assert not rem
        prev = pivot
    return sign*A[-1][-1]

def sig(p):
    return (len(p)-1,sum(v>0 for v in p),sum(v==0 for v in p),sum(v<0 for v in p))

def sturm(g):
    f = S.Poly.from_list(list(reversed(g)),z,domain=S.QQ).sqf_part()
    chain = f.sturm()
    def V(values):
        s = [S.sign(v) for v in values if v]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (f.degree(),V([p.LC()*(-1)**p.degree() for p in chain]),
            V([p.TC() for p in chain]),V([p.LC() for p in chain]))

print("q=2 Gamma and Sturm:",gamma(2),sturm(gamma(2)),flush=True)
# Each Gamma coefficient has degree <=36 in q by the Gaussian-binomial
# degree a(i-a) and binom(a,2)+a(i-a)+binom(i-a,2)=binom(i,2).
C = [interpolate(gamma(y+2)[j] for y in range(37)) for j in range(7)]
print("Gamma coefficient signatures (degree, positive, zero, negative) in y=q-2:",
      list(map(sig,C)),flush=True)

@cache
def gy(y):
    return tuple(evalp(p,y) for p in C)

for y in (37,101,399):
    assert gy(y) == gamma(y+2)
f2 = S.Poly.from_list(list(reversed(gamma(2))),z)
assert signed_psc(gamma(2),6) == f2.LC()*f2.discriminant()

for k in range(1,7):
    D = 36*(2*k-1)
    p = interpolate(signed_psc(gy(y),k) for y in range(D+1))
    assert evalp(p,D+1) == signed_psc(gamma(D+3),k)
    print("Signed PSC index, signature, leading coefficient:",
          6-k,sig(p),p[-1],flush=True)

# The last signed PSC is LC(Gamma)*disc(Gamma). Its positivity, together
# with the LC and constant term, lets the q=2 root count continue on the ray.
def shifted(p,s):
    a = [p[-1]]
    for c in reversed(p[:-1]):
        a = [c+s*a[0]]+[a[j-1]+s*a[j] for j in range(1,len(a))]+[a[-1]]
    return a

def positive(p):
    return p[0]>0 and min(p)>=0

for s in (0,1,2,4,8,16,32,64,128,256,512):
    if all(positive(shifted(v,s)) for v in (C[6],p)):
        print("Leading coefficient and signed resultant strictly positive for q >=",2+s)
        print("Sturm at ray endpoint:",sturm(gy(s)))
        exceptions = []
        for q in range(2,2+s):
            if len(S.factorint(q)) == 1:
                d,a,b,c = sturm(gy(q-2))
                if a-b != d:
                    exceptions.append((q,gy(q-2),(d,a,b,c)))
        print("Counterexamples below ray (q,Gamma,Sturm):",exceptions)
        break
else:
    print("Shift certificate inconclusive")

print("Leading (q-degree, coefficient) by Gamma index:",[(len(v)-1,v[-1]) for v in C])
```
