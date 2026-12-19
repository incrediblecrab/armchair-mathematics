```python
from math import gcd, isqrt
import numpy as np
from sympy import factorint

# Complement the uv CRT scan by fixing j in p^2-1 = j*(uv)^4.
# With z=uv, every possible p occurs among positive Pell solutions
# p^2-j*y^2=1 with y=z^2. No factorization or squarefreeness of j is assumed.
J, PC, Z = 100_000_000, 10**30, 10**9
stats = [0]*7
largest = (0,)
largest_split = (0,)
hits = []
outside = []

def period_end(j, i):
    global largest, largest_split
    a0 = isqrt(j)
    m, b, a = 0, 1, a0
    prev, x = 1, a0
    for _ in range(i):
        m = b*a-m
        b = (j-m*m)//b
        a = (a0+m)//b
        prev, x = x, a*x+prev
        if x > PC:
            return
    # The first period gives norm -1 for even i, +1 for odd i.
    # In the former case the first positive unit is its square.
    if not i % 2:
        x = 2*x*x+1
    if x > PC:
        return
    y = isqrt((x*x-1)//j)
    assert x*x-j*y*y == 1
    X, Y = x, y
    stats[2] += 1
    while x <= PC:
        stats[3] += 1
        z = isqrt(y)
        if z > 1 and z % 2 and z*z == y:
            stats[4] += 1
            u = gcd(z, x-1)
            v = z//u
            assert gcd(u,v) == 1 and (x-1) % u**4 == (x+1) % v**4 == 0
            largest = max(largest, (z,x,j,u,v))
            if min(u,v) > 1:
                stats[5] += 1
                largest_split = max(largest_split, (z,x,j,u,v))
            if z > Z:  # smaller z already excluded by the CRT computation
                stats[6] += 1
                w = 1
                for l,e in factorint(x*x+1).items():
                    if l % 2:
                        w *= int(l)**(int(e)//4)
                q = z*w
                U = x**4-1
                k, rem = divmod(U,q**4)
                assert not rem and k >= 2 and gcd(x,k*q) == 1
                outside.append((x,j,u,v,w))
                if q**9 > x**3*U:
                    P = x*k*q
                    assert U**2 > P**3
                    hits.append((x,q,k,u,v,w,U**2,P**3))
        x,y = X*x+j*Y*y, X*y+Y*x

# Vectorized period discovery. All complete denominators and partial
# quotients fit int32 here. Prune only by rigorous lower bounds on x_i:
# x_i >= product(a_t) >= 2^sum(floor(log2(a_t))), and x_i >= F_(i+1).
lg = np.array([max(0,k.bit_length()-1) for k in range(2*isqrt(J)+3)],
              dtype=np.int32)
bits = PC.bit_length()
step = 1 << 18
for start in range(0,J+1,step):
    ns = np.arange(start,min(start+step,J+1),dtype=np.int32)
    # Since z is odd, j == p^2-1 (mod 16).
    r = ns & 15
    ns = ns[(r==0)|(r==3)|(r==8)|(r==15)]
    a0 = np.sqrt(ns).astype(np.int32)
    a0 += ((a0+1)**2 <= ns).astype(np.int32)
    a0 -= (a0*a0 > ns).astype(np.int32)
    assert np.all((a0*a0 <= ns) & (ns < (a0+1)**2))
    keep = a0*a0 != ns  # square j impossible: difference of squares = 1
    ns, a0 = ns[keep], a0[keep]
    stats[0] += len(ns)
    a = a0.copy()
    m = np.zeros_like(a)
    b = np.ones_like(a)
    L = lg[a].copy()
    live = np.ones(len(a),dtype=bool)
    i, f, g = 0, 1, 1
    while len(ns) and f <= PC:
        m = b*a-m
        b = (ns-m*m)//b
        live &= L < bits
        found = live & (b==1)
        if found.any():
            js = ns[found].tolist()
            stats[1] += len(js)
            for j in js:
                period_end(j,i)
        live &= b != 1
        a = (a0+m)//b
        L += lg[a]
        i += 1
        f,g = g,f+g
        if not i % 8:
            ns,a0,a,m,b,L = (arr[live] for arr in (ns,a0,a,m,b,L))
            live = np.ones(len(ns),dtype=bool)

print("j cap, p cap:", J, PC)
print("nonsquare j, first periods passing lower bound, positive fundamental units",
      "within cap, positive Pell solutions, odd square y>1, nontrivial u and v, z>10^9:", stats)
print("largest (z,p,j,u,v):", largest)
print("largest with both u,v>1:", largest_split)
print("outside earlier z range:", outside[:10], "hits:", hits)
if not hits:
    # Any hit below PC now requires z>Z AND j>J. Hence p^2-1 >= (J+1)(Z+1)^4.
    print("combined uniform p exclusion through:", min(PC,isqrt((J+1)*(Z+1)**4)))
```
