```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from sympy import primerange

I = (0, 3, 8, 14, 19, 22)
A = (9, 64, 121)
P = prod(A)
E1, E2 = A, tuple(sorted(-P//a for a in A))
# z=t+11. C: w²=prod(z²-A_i).
# E1 map (z²,zw^0*w) with ordinate w; E2 map (-P/z²,Pw/z³).

def add(B, x):
    while x:
        k = x.bit_length()-1
        if k not in B:
            B[k] = x
            return True
        x ^= B[k]
    return False

def loc(n,p):
    assert n
    v = 0
    while n%p == 0:
        n //= p
        v ^= 1
    return v | (({1:0,3:1,5:2,7:3}[n%8] if p==2 else
                 int(pow(n%p,(p-1)//2,p)!=1)) << 1)

def descent(e):
    dif = [v-u for u,v in combinations(e,2)]
    S = [p for p in primerange(2,max(dif)+1) if p==2 or any(d%p==0 for d in dif)]
    G = [-1]+S
    rows = {0:1}  # At the real place x-e[0] has positive squareclass.
    print("roots",e,"global squareclass basis",G)
    for p in S:
        B, witnesses = {}, []
        L = 3 if p==2 else 2
        for j,r in enumerate(e):
            a = [r-u for u in e]
            a[j] = prod(u for u in a if u)
            v = loc(a[0],p) | loc(a[1],p)<<L
            if add(B,v):
                witnesses.append(("branch",r,v))
        for k in range(-2,17):
            if len(B)==L: break
            den,step = p**max(-k,0),p**max(k,0)
            for r in e:
                if len(B)==L: break
                for u in range(-max(9,p),max(9,p)+1):
                    if u%p==0: continue
                    a = [den*(r-h)+u*step for h in e]
                    if 0 in a: continue
                    b = [loc(v,p)^loc(den,p) for v in a]
                    if b[0]^b[1]^b[2]: continue
                    v = b[0] | b[1]<<L
                    if add(B,v):
                        witnesses.append(("x",str(F(r*den+u*step,den)),v))
                    if len(B)==L: break
        assert len(B)==L  # local image dimension by E(Q_p)/2E(Q_p)
        col = [loc(g,p) for g in G]
        col = col+[h<<L for h in col]
        old = len(rows)
        for m in range(1,1<<(2*L)):
            if all((m&v).bit_count()%2==0 for v in B.values()):
                add(rows,sum(((m&v).bit_count()%2)<<j for j,v in enumerate(col)))
        print(" p",p,"independent image witnesses",witnesses,"new global rows",len(rows)-old)
    dim = 2*len(G)-len(rows)
    print("ambient, constraint rank, surviving dimension, rank bound:",
          2*len(G),len(rows),dim,dim-2)
    return dim-2

assert [descent(e) for e in (E1,E2)] == [1,0]

def plus(U,V,e):
    if U is None: return V
    if V is None: return U
    x,y = U
    u,v = V
    if x==u and y==-v: return None
    s2 = -sum(e)
    s4 = sum(a*b for a,b in combinations(e,2))
    s = (v-y)/(u-x) if x!=u else (3*x*x+2*s2*x+s4)/(2*y)
    h = s*s-s2-x-u
    return h,s*(x-h)-y

tors = {None}
gens = [(F(r),F(0)) for r in E2]+[(F(0),F(P))]
for T in gens:
    old = set(tors)
    V = T
    while V not in old:
        tors.update(plus(U,V,E2) for U in old)
        V = plus(V,T,E2)
        assert len(tors)<=12

def good(p,e):
    return p>2 and len({r%p for r in e})==3
def order(p,e):
    return 1+sum(sum(y*y%p==prod(x-r for r in e)%p for y in range(p)) for x in range(p))
for e,target in ((E1,4),(E2,len(tors))):
    g = 0
    for p in primerange(3,101):
        if not good(p,e): continue
        n = order(p,e)
        if gcd(g,n)!=g:
            print("torsion reduction",e,p,n)
        g = gcd(g,n)
        if g==target: break
    assert g==target

def sqrtq(q):
    q = F(q)
    if q<0: return None
    a,b = isqrt(q.numerator),isqrt(q.denominator)
    return F(a,b) if a*a==q.numerator and b*b==q.denominator else None

print("E2(Q) order",len(tors))
finite_z = set()
for x in sorted({U[0] for U in tors if U is not None}):
    if not x:
        print("X=0: points at infinity only")
        continue
    z2 = -P/x
    z = sqrtq(z2)
    print("X",str(x),"z²",str(z2),"rational root",z is not None)
    if z is not None:
        finite_z.update((z,-z))
assert -P<0  # z=0, above the origin of E2, has no rational lift.
print("all finite t",sorted(str(z-11) for z in finite_z))
slopes = sorted(z-11 for z in finite_z if z*z not in A)
print("finite nonbranch slopes",slopes)

# Chabauty using the elliptic logarithm on E2: its pullback differential
# is dz/w. Find a good p where the rational torsion sieve leaves only
# disks of known rational points. At a finite branch the differential
# is a unit; at infinity u=1/z, v=w/z³, it is -u du/v, v(0)=±1.
# Its local integral has first term a unit times u or u²/2, respectively.
def modq(q,p): return q.numerator*pow(q.denominator,-1,p)%p
for p in primerange(5,400):
    if not good(p,E1) or not good(p,E2) or P%p==0: continue
    red = {None if U is None else tuple(modq(q,p) for q in U) for U in tors}
    known = {(int(z)%p,0) for z in finite_z} | {("inf",s) for s in (1,-1)}
    curve = {("inf",s) for s in (1,-1)}
    allowed = set(curve)
    sq = {}
    for w in range(p): sq.setdefault(w*w%p,[]).append(w)
    for z in range(p):
        for w in sq.get(prod(z*z-a for a in A)%p,[]):
            curve.add((z,w))
            V = None if not z else ((-P*pow(z,-2,p))%p,(P*w*pow(z,-3,p))%p)
            if V in red: allowed.add((z,w))
    if allowed==known:
        print("Chabauty prime",p,"#C(F_p)",len(curve),"surviving disks",
              sorted(map(str,allowed)),"orders of differential: finite 0, infinity 1")
        break
else:
    print("No single sieve prime below 400; exact characteristic-zero pullback still complete.")

bench = [n for n in range(57) if isqrt(1+24*n)**2==1+24*n]
for t in slopes:
    for h in range(-56//22,56//22+1):
        if not h: continue
        for b in range(57):
            if not 0<=b+h*22<57: continue
            q = 1/(h*t)
            a = 1-b*q
            K = lcm(q.denominator,a.denominator)
            ai,qi = int(a*K*K),int(q*K*K)
            hits = [n for n in range(57) if sqrtq(F(ai+n*qi)) is not None]
            if len(hits)>len(bench): print("WIN",57,qi,ai,hits,"benchmark",bench)
print("benchmark",bench)
```
