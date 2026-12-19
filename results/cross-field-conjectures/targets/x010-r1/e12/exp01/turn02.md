```python
from fractions import Fraction as F
from itertools import combinations
from random import Random
from collections import Counter
import sympy as s

# Normalize the shared vertex to (-1,-1). The two rails are
# x_j(z)=(z-1,j*z-1), for j=a,b with 0<a<1<b and lengths L,w.
# The conjectured endpoints below bound ALL face laws, not just dictionary laws.
a,b,L,w,T,z,A = s.symbols("a b L w T z A", positive=True)
k,t = (b-1)/(b-a),(1-a)/(b-a)
M,N = 1+b*A/(b-1),1-a*A/(1-a)
B = (1-a)*(b-1)-a*b*A
AL,AH = (1-a)*(1-w)/a,(b-1)*(L-1)/b
def same(x,y):
    assert s.factor(x-y) == 0, (x,y)
same(k+t,1)
same(a*k+b*t,1)
same(k*M+t*N,1+A)
same(a*k*M+b*t*N,1)
same(a*a*k*M+b*b*t*N-1,B)

# Upper endpoint, L<1/a: one nonshared low atom at L; upper atoms
# at 1/b and min(w,1). The shared mass is least when the latter is 1.
C = lambda lo,hi,mean:(lo+hi-mean)/(lo*hi)
same(1-k/L-t*C(1/b,1,N.subs(A,AH)), k*(L-1)*(1/L-a))
same(B.subs(A,AH),(b-1)*(1-a*L))
same(s.diff(C(1/b,T,N),T),(N-1/b)*b/T**2)

# Lower endpoint, w<1: one nonshared high atom at w; low atoms
# at 1 and T=min(L,1/a). At rate b the residual factors completely.
M0 = M.subs(A,AL)
same(1-t/w-k*C(1,T,M0), t*(1-w)*(b/(a*T)-1/w))
hub_rate = (b-a-a*(b-1)*z)/((b-a)*w)
same((z-1)-hub_rate*(z-w), a*(b-1)*z*(z-M0)/((b-a)*w))
same(b*(a*z-1)-hub_rate*(a*z-b*w),
     a*a*(b-1)*z*(z-M0)/((b-a)*w))
print("Symbolic endpoint mass, moment, and two-coordinate force identities: exact.")

def X(j,z):
    return (z-1,j*z-1)
def moments(p):
    return tuple(sum(m*x[i]**2 for x,m in p.items()) for i in (0,1))
def check(p,J,r):
    assert min(p.values()) >= 0 and sum(p.values()) == 1
    assert min(J.values(),default=0) >= 0
    for x,m in p.items():
        for i,rate in enumerate((1,r)):
            force = sum(c*(x[i]-(v if x==u else u)[i])
                        for (u,v),c in J.items() if x in (u,v))
            assert force == m*rate*x[i]
def setc(J,x,y,c):
    if x != y:
        key = tuple(sorted((x,y)))
        J[key] = J.get(key,0)+c
def sizebiased(total,lo,hi,mean):
    assert 0 < lo <= mean <= hi
    if lo == hi:
        return {lo:total/lo}
    return {lo:total*(hi-mean)/((hi-lo)*lo),
            hi:total*(mean-lo)/((hi-lo)*hi)}

def endpoints(a,b,L,w,r):
    zero,one = F(0),F(1)
    k,t = (b-1)/(b-a),(1-a)/(b-a)
    low = max(zero,(1-a)*(1-w)/a)
    high = min((b-1)*(L-1)/b,(1-a)*(b-1)/(a*b))
    assert low <= high and 1 < r <= b
    h = X(a,zero)
    answers = []
    for lower,A in [(True,low),(False,high)]:
        M,N = 1+b*A/(b-1),1-a*A/(1-a)
        B = (1-a)*(b-1)-a*b*A
        p,J = {},{}
        if lower and w >= 1:
            x,y = X(a,one),X(b,one)
            p = {x:k,y:t}
            setc(J,x,y,b*k*t)
        elif not lower and L >= 1/a:
            x,y = X(a,1/a),X(b,1/b)
            p = {x:k*a,y:t*b}
            setc(J,x,y,p[x]*p[y])
        elif lower:
            H = X(b,w)
            T = min(L,1/a)
            law = sizebiased(k,one,T,M)
            p = {X(a,z):m for z,m in law.items()}
            p[H] = t/w
            p[h] = 1-sum(p.values())
            for z in [zero,*law]:
                x = X(a,z)
                setc(J,x,H,p[x]*(b-a-a*(b-1)*z)/((b-a)*w))
            if T > 1:
                residual = p[X(a,T)]*a*(b-1)*T*(T-M)/((b-a)*w)
                setc(J,X(a,one),X(a,T),residual/(T-1))
        else:
            law = sizebiased(t,1/b,min(one,w),N)
            p = {X(b,z):m for z,m in law.items()}
            p[X(a,L)] = k/L
            p[h] = 1-sum(p.values())
            for x,y in combinations(p,2):
                setc(J,x,y,p[x]*p[y]*(1-(b-1)*x[1]*y[1]/B))
        assert all(x in (h,X(a,L),X(b,w)) or 0 in x for x in p)
        assert moments(p) == (A,B)
        check(p,J,b)
        theta = (r-1)/(b-1)
        Jr = {tuple(sorted((x,y))):theta*J.get(tuple(sorted((x,y))),0)
                                     +(1-theta)*p[x]*p[y]
              for x,y in combinations(p,2)}
        check(p,Jr,r)
        answers.append(A)
    return tuple(answers)

def run_cycle(a,b,L,w,g):
    h = X(a,F(0))
    tri = [h,X(a,L),X(b,w)]
    k,t = (b-1)/(b-a),(1-a)/(b-a)
    o = [1-k/L-t/w,k/L,t/w]
    if min(o) <= 0: return
    lam = [F(j,sum(g)) for j in g]
    y = tuple(sum(m*x[i] for m,x in zip(lam,tri)) for i in (0,1))
    z = y[0]+1
    if z > min(L,w): return
    sites = tri+[y]
    blue = [i for i,x in enumerate(sites) if x[1]>0]
    red = [i for i,x in enumerate(sites) if x[1]<0]
    if len(red)!=2 or len(blue)!=2: return
    uv = [x*v for x,v in tri]
    den = sum(m*v for m,v in zip(lam,uv))-y[0]*y[1]
    if not den: return
    p3 = sum(m*v for m,v in zip(o,uv))/den
    p = [o[i]-p3*lam[i] for i in range(3)]+[p3]
    if min(p)<=0: return
    p0 = dict(zip(sites,p))
    A,B = moments(p0)
    def products(ij):
        i,j=ij
        return sites[i][0]*sites[j][0]/A,sites[i][1]*sites[j][1]
    f,c = products(red)
    d,e = products(blue)
    det = (1+f)*e-(1+d)*c
    if not det: return
    q,vterm = (f*e-d*c)/det,(d-f)/det
    r = q-vterm*B
    if r<=1: return
    J = {}
    for i,j in combinations(range(4),2):
        u,v = products((i,j))
        c = p[i]*p[j]*(q+(q-1)*u+vterm*v)
        if (i in red)==(j in red):
            assert c==0
        else:
            if c<=0: return
            setc(J,sites[i],sites[j],c)
    check(p0,J,r)
    assert r <= b
    xl,xh = X(a,z),X(b,z)
    theta = (y[1]-xl[1])/(xh[1]-xl[1])
    q3 = sum(c for edge,c in J.items() if y in edge)/p3
    ps = dict(zip(tri,p[:3]))
    ps[xl] = ps.get(xl,0)+p3*(1-theta)
    ps[xh] = ps.get(xh,0)+p3*theta
    Js = {}
    for (i,j),c in J.items():
        if y not in (i,j): setc(Js,i,j,c)
        else:
            other = i if j==y else j
            setc(Js,other,xl,c*(1-theta))
            setc(Js,other,xh,c*theta)
    setc(Js,xl,xh,p3*theta*(1-theta)*(r-q3))
    check(ps,Js,r)
    Bs = (1-a)*(b-1)-a*b*A
    assert moments(ps)==(A,Bs)
    lo,hi = endpoints(a,b,L,w,r)
    assert lo <= A <= hi
    return r,A,Bs,lo,hi

rng = Random(29009)
seen,examples,counts=set(),{},Counter()
for _ in range(18000):
    a = rng.choice([F(1,4),F(1,3),F(1,2),F(2,3),F(3,4)])
    b = rng.choice([F(4,3),F(3,2),F(2),F(5,2),F(3),F(4)])
    L = 1+(1/a-1)*F(rng.randint(1,18),10)
    w = 1/b+(1-1/b)*F(rng.randint(1,18),10)
    g = tuple(rng.randint(1,9) for _ in range(3))
    gg = tuple(F(j,sum(g)) for j in g)
    key=(a,b,L,w,gg)
    if key in seen: continue
    seen.add(key)
    res = run_cycle(a,b,L,w,g)
    if res is None: continue
    r,A,Bs,lo,hi = res
    tag = ("positive minimum" if lo else "zero minimum",
           "horizontal maximum" if L>=1/a else "nonaxis maximum")
    counts[tag]+=1
    if tag not in examples:
        examples[tag]=(a,b,L,w,g,r,A,Bs,lo,hi)
for tag,v in sorted(examples.items()):
    print(tag,"count",counts[tag],
          "a,b,L,w,g,r,A,Bsplit,Amin,Amax:",*[str(x) for x in v])
print("Distinct normalized inputs:",len(seen),
      "positive cycles with checked split and both sharp dictionary endpoints:",sum(counts.values()))
```
