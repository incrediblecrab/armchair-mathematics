```python
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod

# In H23=2.Fi22 let f count fixed commuting neighbors and y fixed
# noncommuting neighbors. y is even, since the central transposition
# swaps the noncommuting neighbors in pairs. Hence
# 1/(2+f+y) >= 1/(2+f) - y/((2+f)*(4+f)).
# In the expectation the y-weighted correction is an expectation over
# the ordered noncommuting pair stabilizer K=Omega_7(3). On the 351
# common commuting neighbors its action is on nonsingular lines.
#
# Compute the complete distribution of fixed lines in this classical
# action by inverting exact counts of pairs of subspaces on which the
# matrix acts as +I and -I. No group-element sampling or character table.
q = 3

@cache
def GL(n):
    return prod(q**n-q**i for i in range(n))

@cache
def O(n, d):  # d = discriminant square class: 0 square, 1 nonsquare
    if n == 0:
        assert d == 0
        return 1
    m = n//2
    if n%2:
        return 2*q**(m*m)*prod(q**(2*i)-1 for i in range(1,m+1))
    eps = (-1)**(d+m)
    return 2*q**(m*(m-1))*(q**m-eps)*prod(q**(2*i)-1 for i in range(1,m))

# A form type (r,n,d) has radical dimension r, nondegenerate rank n.
types = [(r,n,d) for r in range(8) for n in range(8-r)
         for d in range(2 if n else 1)]
def dim(t):
    return t[0]+t[1]
def aut(t):
    r,n,d = t
    return GL(r)*O(n,d)*q**(r*n)

@cache
def sub(subtype, ambient):
    # Number of subspaces of the given type in a possibly degenerate space.
    r,n,d = subtype
    R,N,D = ambient
    total = 0
    for i in range(min(r,R)+1):  # intersection with ambient radical
        j = r-i
        b = N-2*j-n
        e = (D+j+d)%2
        if b < 0 or (b==0 and e):
            continue
        gauss = prod(q**R-q**h for h in range(i))//GL(i)
        # Stabilizer of a totally singular j-space in nondegenerate N.
        par = GL(j)*O(N-2*j,(D+j)%2)*q**(j*(N-2*j)+j*(j-1)//2)
        sing, rem = divmod(O(N,D),par)
        assert not rem
        nondeg, rem = divmod(O(N-2*j,(D+j)%2),O(n,d)*O(b,e))
        assert not rem
        total += gauss*sing*nondeg*q**((R-i)*(j+n))
    return total

def moments(U,V):
    r,n,d = U
    s,m,e = V
    b = 7-2*(r+s)-n-m
    D = (r+s+d+e)%2  # ambient discriminant square
    if b<0 or (b==0 and D):
        return None
    # Image of pointwise stabilizer of U+V in (det,spinor norm).
    im = ({(0,0)} if b==0 else {(0,0),(1,D)} if b==1
          else set(product(range(2),repeat=2)))
    # An extension acting by -I on V and its radical's hyperbolic partners.
    inv = (m%2,(e+s)%2)
    return Q(4,len(im)*aut(U)*aut(V)) if inv in im else Q(0)

pairs = sorted(((u,v) for u in types for v in types if moments(u,v) is not None),
               key=lambda z: -(dim(z[0])+dim(z[1])))
law = {}
for u,v in pairs:
    w = moments(u,v) - sum(p*sub(u,a)*sub(v,b) for (a,b),p in law.items()
                            if dim(a)>=dim(u) and dim(b)>=dim(v))
    assert w>=0, (u,v,w)
    if w:
        law[u,v] = w
K = O(7,0)//4
assert K == 4585351680 and sum(law.values())==1
assert all((K*p).denominator==1 for p in law.values())
assert law[(0,7,0),(0,0,0)] == Q(1,K)

# Recompute the first term using the PSU6(2) distribution from turn 3.
# For odd prime-power order o, one lift has that same order, so its
# total fixed count X22 is congruent to 3510 modulo the underlying prime.
data = """0 7 1/7;0 9 1/27;0 11 2/11;0 15 1/15;1 8 7/64;1 10 1/10;
1 12 7/144;1 18 1/9;2 6 1/576;2 12 1/12;3 5 1/30;3 6 1/72;
3 9 1/27;5 4 37/6144;5 6 5/288;7 6 1/216;9 3 1/1944;
10 6 1/2592;10 12 1/432;13 4 1/768;13 6 1/1728;18 3 1/46656;
21 2 1/36864;37 4 1/55296;45 3 1/77760;53 2 1/147456;
181 2 1/13271040;693 1 1/9196830720"""
first = Q(1,2)
for rec in data.split(';'):
    f,o,w = rec.split()
    f,o,w = int(f),int(o),Q(w)
    x = 1+f
    a = x
    if o in (3,5,7,9,11):
        p = 3 if o==9 else o
        while (a-3510)%p:
            a += 2
    if o==1:
        a=3510
    first -= w*(Q(1,2+x)+Q(1,2+a))/4
print("lower bound on E_Fi22[1/(2+F22)]:", first, float(first))

for d in (0,1):
    line = (0,1,d)
    freq = {}
    for (a,b),p in law.items():
        h = sub(line,a)+sub(line,b)
        freq[h] = freq.get(h,0)+p
    assert sum(h*p for h,p in freq.items())==1
    corr = sum(p*Q(1,(2+h)*(4+h)) for h,p in freq.items())
    print("line action", sub(line,(0,7,0)), "fixed-count law:",
          sorted((h,str(p)) for h,p in freq.items()))
    print("correction upper bound",corr,float(corr),
          "Fi24' lower bound", first-corr, float(first-corr),
          "margin",first-corr-Q(89,325))
```
