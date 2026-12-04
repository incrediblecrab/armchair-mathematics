```python
from fractions import Fraction as F
from math import lcm

# Target d=40v and R=nT/e^2=1/150 for EVERY rational v>=20.
# At scale s the two equal vertex masses have degrees 42s and 38s.
# Each mass can be split between a complete bipartite component (codegree 0)
# and an s-blowup of K_3^{square h} (degree 2hs, edge codegree s).
def profiles(v):
    u = int(v)
    z = v-u
    var = z*(1-z)
    LQ = -2-v/5 + F(401,5)*var/v
    # gamma is the fraction of all triangles in the higher degree class.
    gamma = (2*LQ+3+9*v)/(12*v)
    rows = []
    for s, w in [(u,1-z),(u+1,z)]:
        if not w:
            continue
        for h, share in [(21,gamma),(19,1-gamma)]:
            p = 8*share*v*v/(h*s*s)
            assert 0 < p < F(1,2)
            for a,c,order in [(p,s,s*3**h),(F(1,2)-p,0,4*h*s)]:
                D = 2*h*s
                t = F(D*c,2)
                rows.append((w*a,D,t,c,order))
    mean = lambda f: sum(w*f(D,t,c) for w,D,t,c,_ in rows)
    d = mean(lambda D,t,c:D)
    tbar = mean(lambda D,t,c:t)
    assert (d,tbar,4*tbar/(3*d*d)) == (40*v,8*v*v,F(1,150))
    # A,B,C are n times relative losses in n,e,T, root by root.
    A = lambda D,t,c:D+1
    B = lambda D,t,c:2*(D*D-t)/d
    C = lambda D,t,c:3*(D-c)*t/tbar
    assert mean(lambda *x:B(*x)-2*A(*x)) == LQ <= -v/5
    assert mean(lambda *x:2*B(*x)-A(*x)-C(*x)) == 0
    assert mean(lambda *x:B(*x)-A(*x)) == d+1+LQ > 0
    # Realize these exact masses with whole components, then dilute by replication.
    n0 = lcm(*[(w/order).denominator for w,_,_,_,order in rows])
    assert all((n0*w/order).denominator == 1 for w,_,_,_,order in rows)
    for rep in [1,1000]:
        n = n0*rep
        def qstep(*x): return (1-F(A(*x),n))**2/(1-B(*x)/n)
        def rstep(*x): return (1-F(A(*x),n))*(1-C(*x)/n)/(1-B(*x)/n)**2
        print("v, copies, n*drift(Q)/Q, linear value, n*drift(R)/R:",
              v,rep,float(n*(mean(qstep)-1)),float(LQ),float(n*(mean(rstep)-1)))
    return gamma

for v in [F(20),F(41,2),F(257,11),F(1000001,3)]:
    print("triangle split:", profiles(v))
```
