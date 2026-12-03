```python
from itertools import combinations_with_replacement, product
from math import gcd, lcm, prod, factorial
from functools import cache
from collections import Counter

J = (1, 2, 3, 4, 6, 12)
types = (-6, -3, -2, -1, 1, 2, 3, 4, 6, 12)
order = lambda a: abs(a) * (1 + (a < 0))
mu = {1:1, 2:-1, 3:-1, 4:0, 6:1, 12:0}

def invert(F):
    return tuple(sum(mu[j//i]*F[h] for h,i in enumerate(J) if j%i == 0) for j in J)

@cache
def blocks(A,j):
    out, start = [], 0
    for i,a in enumerate(A):
        m = abs(a)
        h = gcd(m,j)
        sign = -1 if a < 0 and (j//h)%2 else 1
        for b in range(h):
            mask = sum(1 << (start+k) for k in range(b,m,h))
            out.append((i,m//h,sign,mask))
        start += m
    return tuple(out)

def base(A,L):
    F = []
    for j in J:
        b = blocks(A,j)
        p = sum(s==1 for i,m,s,v in b)
        F.append(factorial(p)*prod(m*L[i] if s==1 else 2 for i,m,s,v in b))
    return tuple(F)

witnesses = [(12,),(-6,)] + list(product((4,-2),(3,6,-3)))
cores = [w + (-1,)*u + (-2,)*v + (-3,)*z
         for w in witnesses for u,v,z in product(range(4),range(2),range(2))]
goodblocks = [(i,) for i in (1,2,3,4,6,12,-6)] + [(-1,)*4,(-2,)*2,(-3,)*2]
def scan(A):
    return invert(base(A,(1,)*len(A)))
print("base core tests:",len(cores),"coordinate minima:",
      tuple(map(min,zip(*(scan(A) for A in cores)))))
print("negative cores:",[(A,scan(A)) for A in cores if min(scan(A))<0][:10])
print("removable blocks and unnormalized inversions:",[(A,scan(A)) for A in goodblocks])

@cache
def codes(U):
    d = sum(U)
    def rotate(x):
        y,offset = 0,0
        for m in U:
            mask = (1<<m)-1
            v = (x>>offset)&mask
            y |= (((v<<1)&mask)|(v>>(m-1)))<<offset
            offset += m
        return y
    cyclic = set()
    for v in range(1,1<<d):
        W = {0}
        x = v
        while True:
            W |= {u^x for u in W}
            x = rotate(x)
            if x == v: break
        cyclic.add(frozenset(W))
    zero = frozenset([0])
    spaces, stack = {zero},[zero]
    while stack:
        C = stack.pop()
        for W in cyclic:
            if W <= C: continue
            S = frozenset(c^w for c in C for w in W)
            if S not in spaces:
                spaces.add(S)
                stack.append(S)
    return tuple(spaces)

def fixed_data(C,b,L):
    pos = [(L[i],mask) for i,m,s,mask in b if s==1]
    neg = sum(mask for i,m,s,mask in b if s==-1)
    target = sum(mask for i,m,s,mask in b if s==-1 and L[i]%2)
    patterns = [Counter(),Counter()]
    for c in C:
        if any((c&v) not in (0,v) for i,m,s,v in b): continue
        row = tuple(sorted((ell,int(bool(c&mask))) for ell,mask in pos))
        for r in (0,1):
            if (c&neg) == r*target:
                patterns[r][row] += 1
    return tuple(tuple(sorted(x.items())) for x in patterns)

@cache
def numerator(d,sm,pat):
    D = [1,-1]
    for s,m in sm:
        E = D+[0]*m
        for i,v in enumerate(D): E[i+m] -= s*v
        D = E
    p = sum(s==1 for s,m in sm)
    # The series has denominator dividing (1-t^2)^(p+1).
    # After multiplication by D its numerator has degree <= d+2p+2.
    K = d+2*p+2
    N = [sum(n*prod(k*ell+1-c for ell,c in row) for row,n in pat[k%2])
         for k in range(K+1)]
    H = tuple(sum(v*N[k-i] for i,v in enumerate(D[:k+1])) for k in range(K+1))
    return None if any(H[d+1:]) else H[:d+1]

def ram(q,a):
    return sum(i*mu[q//i] for i in J if q%i==0 and a%i==0)

stats = Counter()
example = None
for nblocks in range(1,7):
    for A in combinations_with_replacement(types,nblocks):
        d = sum(map(abs,A))
        if d>6 or lcm(*map(order,A))!=12: continue
        stats["signed types"] += 1
        B = [blocks(A,j) for j in J]
        for L in product((1,2),repeat=nblocks):
            raw = base(A,L)
            for C in codes(tuple(map(abs,A))):
                stats["boxes"] += 1
                pats = [fixed_data(C,b,L) for b in B]
                twiceF = [v*sum(n for side in pat for row,n in side)
                          for v,pat in zip(raw,pats)]
                mass = invert(twiceF)
                neg = any(x<0 for x in mass)
                nonint = any(x%(2*j) for j,x in zip(J,mass))
                stats["negative inversion"] += neg
                stats["nonintegral orbit count"] += nonint
                H = [numerator(d,tuple(sorted((s,m) for i,m,s,v in b)),pat)
                     for b,pat in zip(B,pats)]
                if None in H: continue
                stats["polynomial"] += 1
                assert not nonint
                assert [2*sum(row) for row in H] == twiceF
                M = [[sum(ram(12//j,a)*h[k] for j,h in zip(J,H)) for a in range(12)]
                     for k in range(d+1)]
                assert all(x%12==0 for row in M for x in row)
                if min(map(min,M))<0: continue
                stats["effective"] += 1
                if neg:
                    print("COUNTEREXAMPLE:",A,L,sorted(C),H,M,mass,flush=True)
                    raise SystemExit
                if len(C)>1 and any(x<0 for h in H for x in h):
                    example = (A,L,sorted(C),tuple(x//2 for x in twiceF),
                               tuple(x//(2*j) for j,x in zip(J,mass)))
print("exact full-series census, d<=6, lengths 1 or 2:",dict(stats))
print("effective example with some negative graded trace:",example)
```
