```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import comb, factorial, lcm, prod
from sympy import QQ
from sympy.polys.rings import ring

R, u = ring("u", QQ)
q, O, I = u+3, R.zero, R.one
ambient, empty = (0,7,0), (0,0,1)

@cache
def gaussian(n,k):
    if k < 0 or k > n:
        return O
    if k == 0 or k == n:
        return I
    return gaussian(n-1,k-1) + q**k*gaussian(n-1,k)

def signs(d):
    return (1,) if not d else ((0,) if d%2 else (1,-1))

@cache
def orth(d,s):
    if d == 0:
        return I
    h = d//2
    if d%2:
        return 2*q**(h*h)*prod((q**(2*i)-1 for i in range(1,h+1)),start=I)
    return 2*q**(h*(h-1))*(q**h-s)*prod((q**(2*i)-1 for i in range(1,h)),start=I)

@cache
def subflats(A):
    # Choose the intersection with the ambient radical. In the nondegenerate
    # quotient choose the isotropic radical and then a nondegenerate subspace.
    e,m,s = A
    nums = defaultdict(lambda: O)
    iso = I
    for i in range(m//2+1):
        h = m-2*i
        if not iso:
            break
        for ell in range(h+1):
            c = h-ell
            for a in signs(ell):
                for b in signs(c):
                    if h%2 == ell%2 == 0 and a*b != s:
                        continue
                    orbits = 2 if ell%2 and c%2 else 1
                    nd = (orbits*orth(h,s)).exquo(orth(ell,a)*orth(c,b))
                    for j in range(e+1):
                        nums[j+i,ell,a] += gaussian(e,j)*q**((e-j)*(i+ell))*iso*nd
        if h >= 2:
            singular_lines = gaussian(h-1,1) + (s*q**(h//2-1) if h%2 == 0 else O)
            iso = (iso*singular_lines).exquo(gaussian(i+1,1))
    for d in range(e+m+1):
        assert sum((w for (j,h,t),w in nums.items() if j+h==d),O) == gaussian(e+m,d)
    return {B:w for B,w in nums.items() if B[1]!=1 and B[1:]!=(2,-1) and w}

def add_interval(dst, weight, high, src):
    for i,c in enumerate(src):
        w = weight*c
        for j in range(high+1):
            dst[i+j] += w

@cache
def augmented(A,b):
    d = sum(A[:2])+b
    if not d:
        return (I,)
    out = [O]*(d+1)
    for B,w in subflats(A).items():
        for j in range(b+1):
            gap = d-sum(B[:2])-j
            if gap:
                add_interval(out,(-1)**(gap+1)*comb(b,j)*w,gap,augmented(B,j))
    return tuple(out)

def gamma(H):
    rest = list(H)
    g = []
    for i in range(4):
        g.append(rest[i])
        for j in range(7-2*i):
            rest[i+j] -= g[-1]*comb(6-2*i,j)
    assert not any(rest)
    return g

# Propositions 4.6-4.7 combined: a proper flat of corank d contributes
# (-1)^(d+1) (1+...+x^(d-1)) times its lower augmented polynomial.
H = [[O]*7 for _ in range(7)]
for B,w in subflats(ambient).items():
    for j in range(7-sum(B[:2])):
        gap = 7-j-sum(B[:2])
        add_interval(H[j],(-1)**(gap+1)*w,gap-1,augmented(B,j))
rows = [gamma(L) for L in H]  # coefficient of binom(n,j), no interpolation

new = [O]*7
for j in range(6):
    gap = 6-j
    add_interval(new,(-1)**(gap+1)*comb(7,j)*I,gap,augmented(empty,j))
loss = gamma([7*x-y for x,y in zip(augmented(empty,6),new)])
a = (1,114,720,272)
assert loss == [I*c for c in a]
print("Independent binomial-basis gamma rows at q=3:",
      [tuple(int(p.get((0,),0)) for p in row) for row in rows],flush=True)

def direct_disc(g):
    A,B,C,D = g
    return B**2*C**2-4*A*C**3-4*B**3*D-27*A**2*D**2+18*A*B*C*D

for n in range(9):
    for k in range(1+(n>=7)):
        g = [sum((comb(n,j)*rows[j][i] for j in range(7)),O)-k*a[i] for i in range(4)]
        d = direct_disc(g)
        print("small n,k",n,k,"D terms",len(d),"all nonzero coefficients positive with positive constants",
              all(min(p.values())>0 and p.get((0,),0)>0 for p in [*g,d]),flush=True)

den = lcm(*(int(c.denominator) for row in rows for p in row for c in p.values()))
scale = 5040*den
stride = 4*max(i for row in rows for p in row for (i,) in p)+1
Z = 25*stride

def falling(n0,j):
    L = [1]
    for i in range(j):
        L = [(n0-i)*x+y for x,y in zip(L+[0],[0]+L)]
    return L

def mul(A,B):
    C = defaultdict(int)
    for i,c in A.items():
        for j,d in B.items():
            C[i+j] += c*d
    return {i:c for i,c in C.items() if c}

def joint(n0):
    F = []
    for t in range(4):
        g = defaultdict(int)
        for j,row in enumerate(rows):
            for (i,),c in row[t].items():
                num = int(c.numerator)*scale
                den = int(c.denominator)*factorial(j)
                assert num%den == 0
                for v,f in enumerate(falling(n0,j)):
                    g[i+v*stride] += (num//den)*f
        end = g.copy()
        for v,f in enumerate(falling(n0,6)):
            end[v*stride] -= a[t]*f*(scale//5040)
        F.append({i:c for i,c in (dict(g)|{Z+i:c for i,c in end.items()}).items() if c})
    A,B,C,D = F
    bc,ad = mul(B,C),mul(A,D)
    out = defaultdict(int)
    for w,X,Y in ((1,bc,bc),(18,bc,ad),(-27,ad,ad),
                  (-4,mul(A,C),mul(C,C)),(-4,mul(B,D),mul(B,B))):
        for i,c in mul(X,Y).items():
            out[i] += w*c
    d = {i:c for i,c in out.items() if c}
    print("n shift",n0,"scale",scale,"D multidegrees",
          (max(i%stride for i in d),max(i//stride%25 for i in d),max(i//Z for i in d)),
          flush=True)
    for z in range(5):
        L = [c for i,c in d.items() if i//Z==z]
        print("z",z,"terms",len(L),"negative",sum(c<0 for c in L),
              "min",Fraction(min(L),scale**4),"constant",Fraction(d.get(z*Z,0),scale**4))
    print("gamma endpoints all nonnegative, strictly positive constants:",
          all(min(p.values())>0 and p.get(0,0)>0 and p.get(Z,0)>0 for p in F),flush=True)

joint(7)
joint(9)
```
