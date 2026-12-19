```python
import math
from fractions import Fraction as F

# Test a constructive face model, uniformly down to b/a=0, without an LP.
# In each block write X=A+, Y=A-, and L=(B1,-B2). A default (++ ) Bob
# pair forces Y=+; a single flip forces X=L1 and leaves Y free.
J = 8

def experiment(fs):
    k = len(fs)
    n = 2*k
    directions = [v for i,j in fs for v in ((i,j),(-j,i))]
    R = min([F(1,2)] + [F(i*i,2*j*j) for i,j in directions])
    C = []
    B = F(0)
    for i,j in fs:
        h = i*i+j*j
        for sign in (1,-1):
            row = []
            for r,(v,w) in enumerate(directions):
                f = [F(0)]*(J+1)
                bound = F(0)
                for (u,s),sg in (((i,j),1),((-j,i),sign)):
                    a,b = F(s*s,u*u),F(w*w,v*v)
                    fac = F((1 if r%2==0 else -1)*sg*abs(u),h*abs(v))
                    c0,c1 = fac*u*v,fac*s*w
                    # Taylor expansion of (c0+c1*z)/(1+z)*sqrt((1+a*z)/(1+b*z)).
                    g = [F(1)]
                    for l in range(J):
                        g.append((((a-b)/2-l*(a+b))*g[l]
                                  - (l-1)*a*b*(g[l-1] if l else 0))/(l+1))
                    prev = F(0)
                    for l in range(J+1):
                        prev = c0*g[l]+(c1*g[l-1] if l else 0)-prev
                        f[l] += prev
                    bound += 4*(abs(c0)+R*abs(c1))
                B = max(B,bound)
                row.append(f)
            C.append(row)

    # m_r is the desired mean of L_r. Use it from the owner's Y row.
    # With rare disjoint events of mass q on which only Y_i is negative,
    # prescribe conditional L means h_ir=(m_r-C[Y_i,r])/(2q).
    # In each Bob pair h_i1+h_i2>=0: W(v1-v2) is a positive multiple
    # of the owner's Y vector. Thus (++),(-+),(+-) suffice, independently
    # per pair; in the negative-Y owner's pair the sum is zero.
    m = [C[2*(r//2)+1][r] for r in range(n)]
    one = [F(1)]+[F(0)]*J
    flip = [[v-a for v,a in zip(one,mr)] for mr in m]  # 2*p'_r
    mus = [[a+b-c for a,b,c in zip(C[2*i][2*i],m[2*i],one)] for i in range(k)]
    cos = [F(i*i-j*j,i*i+j*j) for i,j in fs]
    sin = [F(2*i*j,i*i+j*j) for i,j in fs]
    for i in range(k):
        assert mus[i][:2] == [cos[i],-2*cos[i]]
        for r,(v,w) in enumerate(directions):
            j = r//2
            dcos = cos[i]*cos[j]+sin[i]*sin[j]
            a = (1+F(w*w,v*v))/2
            assert C[2*i+1][r][:2] == [1,-a]
            assert C[2*i][r][:2] == [cos[i],-2*cos[i]+(-1)**r*a*dcos]
            assert (i==j) == (abs(dcos)==1)

    def verify(d):
        # Cauchy on |z|=R gives one common tail bound per correlation.
        tail = B/R**(J+1)/(1-d/R)
        def enclosure(f,order,terms):
            assert all(v==0 for v in f[:order])
            lo = hi = f[order]
            for l in range(order+1,J+1):
                t = f[l]*d**(l-order)
                lo += min(0,t)
                hi += max(0,t)
            e = terms*tail*d**(J+1-order)
            return lo-e,hi+e
        q0 = F(0)
        for i in range(k):
            for r in range(n):
                f = [a-b for a,b in zip(m[r],C[2*i+1][r])]
                lo,hi = enclosure(f,2,2)
                q0 = max(q0,-lo/2,hi/2)
        # q=q0*z^2 makes every conditional mean valid. Remove all rare
        # events. The bulk uses only the default Bob string and one-flip
        # strings, with Y all positive. Each bulk flip probability differs
        # from p'_r=(1-m_r)/2 by at most k*q.
        slack = None
        def record(x):
            nonlocal slack
            slack = x if slack is None else min(slack,x)
        for r in range(n):
            lo,_ = enclosure(flip[r],1,1)
            record(lo-2*k*q0*d)
        total = [sum(col) for col in zip(*flip)]
        for i in range(k):
            for sg in (-1,1):
                f = [o+sg*u-v for o,u,v in zip(one,mus[i],total)]
                lo,_ = enclosure(f,0,2+n)
                record(lo-4*k*q0*d*d)
            for r in range(n):
                if r//2 == i:
                    continue
                # Residual unconditional bulk X mean differs from mu_i^0
                # by at most 3*k*q. At a non-owner one-flip event the
                # required X mean is (mu_bulk - C_bulk[X_i,r])/(2*p_r).
                for sg in (-1,1):
                    f = [a+sg*(b-c) for a,b,c in zip(flip[r],mus[i],C[2*i][r])]
                    lo,_ = enclosure(f,1,4)
                    record(lo-6*k*q0*d)
        return slack,q0

    d = F(1)
    while d > R/2:
        d /= 2
    for _ in range(100):
        slack,q0 = verify(d)
        if slack > 0:
            print("CONSTRUCTIVE CONTINUUM",k,"frames",fs,"0 <= (b/a)^2 <=",d,
                  "q0 upper dyadic",math.ceil(q0*2**20),"/2^20",
                  "minimum scaled slack >=",math.floor(slack*2**60),"/2^60",
                  flush=True)
            return
        d /= 2
    raise AssertionError("no certified interval")

sets = [
    [(143,24),(55,48),(5,12)],
    [(12,5),(4,3),(21,20),(5,12)],
    [(15,8),(3,2),(4,3),(20,21),(3,4)],
    [(40,9),(5,12),(15,8),(9,40),(21,20),(24,7)],
    [(40,9),(5,12),(15,8),(9,40),(21,20),(24,7),(35,12)],
    [(12,j) for j in range(3,15)],
]
for fs in sets:
    experiment(fs)
```
