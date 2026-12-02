```python
from fractions import Fraction as F
from math import comb, lcm

def C(n, d):
    if d < 0:
        return 0
    return (-1)**d * comb(d-n-1, d) if n < 0 else comb(n, d)

def bernoulli(vals):
    den = lcm(*range(1, len(vals)+1))
    num = 0
    for j in range(len(vals)):
        num += (-1)**j * vals[0] * (den//(j+1))
        vals = [b-a for a,b in zip(vals, vals[1:])]
    return F(num, den)

def beta(d, i, e, j):
    # B(C(z+i,d) C(z+j,e)); coefficient extraction in
    # (1+X)^i(1+Y)^j * integral_0^1 du/((1+uX)(1+(1-u)Y)).
    assert 0 <= i <= d and 0 <= j <= e
    return F((-1)**(d-i+e-j), (d+e+1)*comb(d+e, d-i+j))

def grouped(k, r, z):
    def colpair(i, x):
        a = x+i-k-1
        return C(a,x)-C(a-z,x), C(a-1-z,x)-C(a-1,x)
    u,v = colpair(0,2*k+2)
    s = 0
    for h in range(r+1):
        w,y = colpair(k+1-h,2*h+1+(h<r))
        s += (-2)**h * (u*y-v*w)
    return (-1)**k*s

for k in (8,9):
    N = 2*k+2
    T = F(1,(N+1)*comb(N,k+1))
    nodes = range(5*k+4)
    multiplicities = [0]*(k+1)
    for mask in range(1<<k):
        mu = tuple(2*i-1+((mask>>(i-1))&1) for i in range(k,0,-1))
        lam = tuple(v for v in range(N,0,-1) if v not in mu)
        r = (mask & -mask).bit_length()-1 if mask else k
        multiplicities[r] += 1
        for j,y in enumerate(mu):
            assert [C(x-y+i-j-1,x-y) for i,x in enumerate(lam)] == [
                int(i==j+1)+2*(y%2)*int(i==j+2) for i in range(k+2)]
        assert all(lam[k+1-h]==2*h+1+(h<r) for h in range(r+1))

    old = [grouped(k,0,z) for z in nodes]
    assert old == [(-1)**(k+1)*z*C(z+k,N-1) for z in nodes]
    assert bernoulli(old) == (-1)**(k+1)*beta(N-1,k,1,0) == -T
    increments = []
    for r in range(k):
        new = [grouped(k,r+1,z) for z in nodes]
        diff = [b-a for a,b in zip(old,new)]
        # Pascal reduces the adjacent-class difference to two Wronskians:
        # W_d=A(z+1)C(z+r,d)-A(z)C(z+r+1,d), A(z)=C(z+k,N).
        def W(z,d):
            return C(z+k+1,N)*C(z+r,d)-C(z+k,N)*C(z+r+1,d)
        scalar = (-1)**k*(-2)**r
        assert diff == [scalar*(W(z,2*r+2)+2*W(z,2*r+3)) for z in nodes]
        def BW(d):
            return beta(N,k+1,d,r)-beta(N,k,d,r+1)
        s = k+r+2
        step = F(2**(r+1),s*(s+1)*comb(2*s+1,s))
        assert BW(2*r+2) == 0
        assert bernoulli(diff) == 2*scalar*BW(2*r+3) == step
        assert step == (T/(2*k+5) if r==0 else increments[-1]*F(s-1,2*s+1))
        increments.append(step)
        old = new
    largest = -T+sum(increments)
    assert largest == bernoulli(old) < -T+2*T/(2*k+5) < 0
    print("k",k,"class sizes",multiplicities,"first increment / target",
          increments[0]/T,"last increment / target",increments[-1]/T,
          "largest subtotal / target",largest/T,
          "strict upper bound / target",-1+F(2,2*k+5),flush=True)
```
