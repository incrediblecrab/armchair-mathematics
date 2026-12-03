```python
from math import gcd
from fractions import Fraction
from itertools import product

def iroot(n,k):
    if n < 2:
        return n
    x = 1 << ((n.bit_length()+k-1)//k)
    while True:
        y = ((k-1)*x+n//x**(k-1))//k
        if y >= x:
            return x
        x = y

def local_roots(l):
    roots = [r for r in range(l) if pow(r,5,l)==2]
    levels = [[0], roots]
    deriv = {r:pow(5*r**4,-1,l) for r in roots}
    m = l
    for b in range(2,257):
        roots = [r + m*((-(pow(r,5,m*l)-2)//m * deriv[r%l])%l)
                 for r in roots]
        m *= l
        assert all(pow(r,5,m)==2%m for r in roots)
        levels.append(roots)
    return levels

def convergent(p,q,k):
    if q==1:
        return (2*p-1)**5 < 32*k and k < (p+1)**5
    b = pow(p,-1,q)
    a = (p*b-1)//q
    return (p+a)**5 < k*(q+b)**5 and k*(2*q-b)**5 < (2*p-a)**5

# For u^3 > T, p/u is within 1/(5u^2) of alpha = 2^(1/5).
# The same p/u is a convergent of this dyadic approximation, by Legendre.
U = 1 << 16384
scale = 8*U**2
num = iroot(2*scale**5,5)
assert num**5 < 2*scale**5 < (num+1)**5
top,bottom = num,scale
v0,v1,w0,w1 = 0,1,1,0
cf = {109:set(),151:set()}
count = 0
Tmax = (3*151)**256
while bottom:
    j,rem = divmod(top,bottom)
    p,u = j*v1+v0,j*w1+w0
    if u>U:
        break
    if p**5 > 2*u**5:
        T = p**5-2*u**5
        if T<=Tmax and u**3>T:
            z,a = T,0
            while z%3==0:
                z//=3
                a+=1
            for l in cf:
                y,b = z,0
                while y%l==0:
                    y//=l
                    b+=1
                if y==1 and max(a,b)<=256:
                    cf[l].add((a,b,p,u))
    count+=1
    v0,v1,w0,w1 = v1,p,w1,u
    top,bottom = bottom,rem
print("large-u dyadic CF fractions tested",count,"u bound 2^16384",flush=True)

# Local image of primitive pairs. Nonzero residues at a prime prohibit
# simultaneous divisibility; skipping nonsurviving T loses no solution.
mods = (11,25,31,41,61,71,101)
ok = {}
for m in mods:
    ok[m] = {(x**5-2*y**5)%m for x in range(m) for y in range(m)
             if gcd(gcd(x,y),m)==1}
A = [3**a for a in range(257)]
ra = local_roots(3)
for l in (109,151):
    B = [l**b for b in range(257)]
    rb = local_roots(l)
    inv = [pow(x,-1,B[-1]) for x in A]
    ans = set(cf[l])
    survivors = branches = 0
    for a,X in enumerate(A):
        for b,Y in enumerate(B):
            T = X*Y
            if any(T%m not in ok[m] for m in mods):
                continue
            survivors+=1
            C = iroot(T,3)
            # If |u|<=C, p<=3C. For small T just check all signed u.
            if 6*C*C>=T:
                for u in range(-C,C+1):
                    V = T+2*u**5
                    if V>0:
                        p=iroot(V,5)
                        if p**5==V and gcd(p,u)==1:
                            ans.add((a,b,p,u))
                continue

            # Since gcd(u,T)=1, p=r*u mod T for a Hensel/CRT root.
            # Rational reconstruction: stop at first remainder <=3C.
            # Later denominators exceed T/(2*3C)>C.
            for s in rb[b]:
                r = ra[a][0] + X*(((s-ra[a][0])*inv[a])%Y)
                x,p,h,u = T,r,0,1
                while p>3*C:
                    j,rem=divmod(x,p)
                    x,p,h,u=p,rem,u,h-j*u
                branches+=1
                if p and abs(u)<=C and gcd(p,u)==1 and p**5-2*u**5==T:
                    ans.add((a,b,p,u))

    print("ell",l,"locally surviving exponent pairs",survivors,
          "rational reconstruction branches",branches,flush=True)
    print("ALL primitive (a,b,p,u) through |u|<=2^16384:",sorted(ans),flush=True)
    for a,b,p,u in sorted(ans):
        if u>0 and p*u>1:
            T=3**a*l**b
            P=2*T*p*u
            print("swapped", (p,u,2,T), "CF",convergent(p,u,2),
                  "R",Fraction(min(p**5,2*u**5)**2,P**3),flush=True)
```
