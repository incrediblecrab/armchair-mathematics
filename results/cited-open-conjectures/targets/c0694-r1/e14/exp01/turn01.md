```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import factorial, isqrt, lcm, prod

n, q = 64, 2016
shapes = [
    (13,11,8,6,6,5,4,3,3,2,1,1,1),
    (14,11,8,6,5,4,4,3,3,2,1,1,1,1),
    (8,)*8,
]
w = [Fraction(1514831,1605632), Fraction(808277,14450688), Fraction(1,8192)]
assert sum(w) == 1-Fraction(1,q)
den = lcm(*(x.denominator for x in w))
W = [int(x*den) for x in w]

def beta(lam):
    return tuple(a+len(lam)-i-1 for i,a in enumerate(lam))

@cache
def dim(b):
    s = sum(b)-len(b)*(len(b)-1)//2
    v, rem = divmod(factorial(s)*prod(x-y for x,y in combinations(b,2)),
                    prod(factorial(x) for x in b))
    assert rem == 0
    return v

@cache
def chi(b, c):
    if not c:
        return dim(b)
    ans = 0
    for i,x in enumerate(b):
        y = x-c[0]
        if y >= 0 and y not in b:
            bb = tuple(sorted(b[:i]+b[i+1:]+(y,), reverse=True))
            ans += (-1)**sum(y<z<x for z in b)*chi(bb,c[1:])
    return ans

def parts(s, cap):
    if not s:
        yield ()
    for h in range(min(s,cap),1,-1):
        for p in parts(s-h,h):
            yield (h,)+p

def generator(c):
    z = factorial(n)//(factorial(n-sum(c))*prod(h**m*factorial(m)
                                                for h,m in Counter(c).items()))
    t = []
    for lam in shapes:
        b = beta(lam)
        u,rem = divmod(z*chi(b,c),dim(b))
        assert not rem
        t.append(u)
    return t+[z]

def bez(a,b):
    if a and b%a == 0:
        return abs(a), (1 if a>0 else -1), 0
    r,s,t,rr,ss,tt = a,1,0,b,0,1
    while rr:
        h = r//rr
        r,s,t,rr,ss,tt = rr,ss,tt,r-h*rr,s-h*ss,t-h*tt
    return (r,s,t) if r>0 else (-r,-s,-t)

# First four columns: theta_1,theta_2,theta_3,k. The remaining columns
# track the unimodular operations on the original class and period rows.
def hnf(G):
    m = len(G)
    A = [v[:] + [int(i==j) for j in range(m)] for i,v in enumerate(G)]
    j, piv = 0, []
    for k in range(4):
        t = next((i for i in range(j,m) if A[i][k]),None)
        if t is None:
            continue
        A[j],A[t] = A[t],A[j]
        for i in range(j+1,m):
            a,b = A[j][k],A[i][k]
            if not b:
                continue
            g,u,v = bez(a,b)
            x,y = A[j],A[i]
            A[j] = [u*h+v*l for h,l in zip(x,y)]
            A[i] = [-(b//g)*h+(a//g)*l for h,l in zip(x,y)]
        if A[j][k]<0:
            A[j] = [-h for h in A[j]]
        for i in range(j):
            t = A[i][k]//A[j][k]
            A[i] = [a-t*b for a,b in zip(A[i],A[j])]
        piv.append(k)
        j += 1
    assert all(not any(v[:4]) for v in A[j:])
    assert all(v[:4] == [sum(t*g[i] for t,g in zip(v[4:],G))
                         for i in range(4)] for v in A)
    return dict(zip(piv,A[:j]))

def search(H,G,types):
    m = len(G)
    B = [H.get(i,[0]*(4+m)) for i in range(4)]
    period = B[3][3]
    assert period>0 and q%period==0
    # Look up the minimum within the largest of the 2015 ellipsoids.
    # A missing entry cannot yield a strict violation at any residue.
    cap = den*q//4
    best = {}
    def choices(offset,step,bound):
        if not step:
            return (0,) if abs(offset)<=bound else ()
        return range(-((bound+offset)//step),(bound-offset)//step+1)
    for a in choices(0,B[0][0],isqrt(cap//W[0])):
        x = a*B[0][0]
        s1 = W[0]*x*x
        for b in choices(a*B[0][1],B[1][1],isqrt((cap-s1)//W[1])):
            y = a*B[0][1]+b*B[1][1]
            s2 = s1+W[1]*y*y
            offset = a*B[0][2]+b*B[1][2]
            k0 = a*B[0][3]+b*B[1][3]
            for c in choices(offset,B[2][2],isqrt((cap-s2)//W[2])):
                z = offset+c*B[2][2]
                score = s2+W[2]*z*z
                k = k0+c*B[2][3]
                u = k%period
                if u not in best or score<best[u][0]:
                    best[u] = (score,(a,b,c),k,(x,y,z))
    violations, equal = [], 0
    for r in range(1,q):
        if r%period not in best:
            continue
        score,abc,k,theta = best[r%period]
        gap = den*r*(q-r)-q*score
        if gap==0:
            equal += 1
        if gap<=0:
            continue
        mult = abc+((r-k)//period,)
        coeff = [sum(t*v[4+i] for t,v in zip(mult,B)) for i in range(m)]
        v = [sum(t*g[i] for t,g in zip(coeff,G)) for i in range(4)]
        assert v==list(theta)+[r]
        violations.append((r,gap,theta,coeff[:-1]))
    print("kernel period",period,"violating residues",len(violations),
          "tight minima",equal,flush=True)
    if violations:
        r,gap,theta,coeff = min(violations,key=lambda t:
              (max(map(abs,t[3])),sum(map(abs,t[3])),-t[1],t[0]))
        k = sum(a*g[3] for a,g in zip(coeff,G))
        assert k%q==r
        print("separator",[(c,a) for c,a in zip(types,coeff) if a],
              "k",k,"r",r,"theta",theta,
              "RHS minus LHS",Fraction(gap,den),flush=True)
        print("maximum RHS minus LHS",Fraction(max(t[1] for t in violations),den),
              flush=True)
    return len(violations)

types = [c for s in range(8) for c in parts(s,s) if (s-len(c))%2==0]
rows = [generator(c) for c in types]
print("type: theta_1,theta_2,theta_3,class size")
for c,g in zip(types,rows):
    print(c,g)
for support in (4,5,6,7):
    m = sum(sum(c)<=support for c in types)
    G = rows[:m]+[[0,0,0,q]]
    H = hnf(G)
    print("support <=",support,"HNF",[v[:4] for v in H.values()],flush=True)
    search(H,G,types[:m])
```
