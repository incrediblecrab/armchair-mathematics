```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from fractions import Fraction as F
from sympy import factorint

# Positive controls: prioritize short sextets that really do occur in the
# benchmark. Can rank-one Chabauty certify extension bounds for these too?
def canon(s):
    b = s[0]
    h = gcd(*(x-b for x in s))
    i = tuple((x-b)//h for x in s)
    j = tuple(i[-1]-x for x in reversed(i))
    if i<=j: return i,b,h
    return j,s[-1],-h

def sq(q):
    q = F(q)
    if q<0: return False
    return isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator

controls = defaultdict(set)
# Beyond the last scanned root, successive roots of 1 mod 24 differ by
# at least 2, making a single gap exceed 28 once the root exceeds 168.
B = [n for n in range(1300) if sq(1+24*n)]
for j,b in enumerate(B):
    tail = [x for x in B[j+1:] if x-b<=28]
    for s in combinations(tail,5):
        I,start,h = canon((b,)+s)
        t = F(1+24*start,24*h)
        assert all(sq((t+i)/t) for i in I)
        controls[I].add(t)
print("distinct known six-hit shapes of span <=28 in 1+24n:",len(controls),flush=True)

def insert(B,v):
    while v:
        k = v.bit_length()-1
        if k not in B:
            B[k] = v
            return
        v ^= B[k]

@lru_cache(maxsize=250000)
def loc(v,p):
    assert v
    if not p: return int(v<0)
    n = 0
    while v%p==0:
        n ^= 1
        v //= p
    if p==2:
        return n | ((((v-1)//2)&1)<<1) | ((((v*v-1)//8)&1)<<2)
    return n | (int(pow(v%p,(p-1)//2,p)!=1)<<1)

def hil(a,b,p):
    if not p: return a&b
    u,v = a&1,b&1
    if p==2: return ((a>>1)&(b>>1)&1) ^ (u*(b>>2)) ^ (v*(a>>2))
    return (u*v*((p-1)//2) ^ u*(b>>1) ^ v*(a>>1))&1

@lru_cache(None)
def supp(d): return tuple(map(int,factorint(d)))

def rank_bound(I):
    K = prod(I[1:])
    roots = sorted(-K//i for i in I[1:])
    shift = roots[0]
    h = prod(int(p)**(int(v)//2) for p,v in
             factorint(gcd(*(r-shift for r in roots))).items())
    e = tuple((r-shift)//(h*h) for r in roots)
    dif = [v-u for u,v in combinations(e,2)]
    S = sorted({2}.union(*(supp(d) for d in dif)))
    G = [-1]+S
    rows = {}
    detail = []
    for p in [0]+S:
        L = 1 if not p else 3 if p==2 else 2
        goal = 2 if not p else 6 if p==2 else 4
        basis = {}
        def take(b):
            assert b[0]^b[1]^b[2]^b[3]^b[4]==0
            insert(basis,sum(v<<(j*L) for j,v in enumerate(b[:4])))
        for r in e:
            a = [r-u for u in e]
            a[a.index(0)] = prod(v for v in a if v)
            take(tuple(loc(v,p) for v in a))
        if p and len(basis)<goal:
            levels = set(range(-3,4))
            for d in dif:
                k=0
                while d%p==0:
                    d//=p
                    k+=1
                levels.update(range(max(0,k-2),k+5))
            for k in sorted(levels):
                if len(basis)==goal: break
                den,step = p**max(-k,0),p**max(k,0)
                for r in e:
                    if len(basis)==goal: break
                    for u in range(1,17 if p==2 else 2*p):
                        if not u%p: continue
                        a = [den*(r-x)+u*step for x in e]
                        if 0 in a: continue
                        b = [loc(v,p)^loc(den,p) for v in a]
                        if b[0]^b[1]^b[2]^b[3]^b[4]: continue
                        take(b)
                        if len(basis)==goal: break
        assert len(basis)<=goal
        old=len(rows)
        for w in basis.values():
            b = [(w>>(j*L))%2**L for j in range(4)]
            fifth = b[0]^b[1]^b[2]^b[3]
            insert(rows,sum(hil(loc(g,p),s^fifth,p)<<(j*len(G)+i)
                            for j,s in enumerate(b) for i,g in enumerate(G)))
        detail.append((p,len(basis),len(rows)-old))
    return 4*len(G)-len(rows)-4,(K,shift,h),e,detail

hist = Counter()
low = []
for I,ts in sorted(controls.items()):
    b,model,e,detail = rank_bound(I)
    assert b>=0
    hist[b]+=1
    if b<2:
        print("LOW RANK six-hit control",I,"actual slopes",sorted(map(str,ts)),
              "rank upper",b,"model",model,e,"local certificate",detail,flush=True)
        low.append(I)
print("Jacobian rank upper bound histogram on actual six-hit controls:",sorted(hist.items()))
print("eligible for certified Chabauty:",len(low),"out of",len(controls))
```
