```python
from fractions import Fraction as Q
from operator import add, sub, mul, xor
from random import Random
from sympy import Poly, symbols, factorint, QQ
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_factor

X = symbols("X")

def trace_test(z, p=0):
    kw = dict(modulus=p) if p else dict(domain=QQ)
    x, one, zero = (Poly(v, X, **kw) for v in (X, 1, 0))
    A, B, C, D = one, zero, zero, one
    for v in z:
        A, B, C, D = A*x+B, A*v, C*x+D, C*v
    assert A+D == x**len(z), (A+D).as_expr()

def replay(word, k, plus=add, minus=sub, times=mul):
    n = len(word)//2
    L, R = [0]*(k+1), [0]*(k+1)
    seen = [set(), set()]
    def rhs(i):
        return times(R[0], L[i-2]) if i%4 in (2,3) else times(L[0], R[i-2])
    for j, v in enumerate(word):
        assert v != 0
        side = j%2
        moving, fixed = (R,L) if side else (L,R)
        seen[side].add(tuple(moving))
        moving[0] = plus(moving[0], v)
        for i in range(2,k+1):
            moving[i] = minus(rhs(i), fixed[i])
            if not side and i == 2:
                L[1] = L[2]
        assert L[1] == L[2] and R[1] == 0
        assert all(plus(L[i],R[i]) == rhs(i) for i in range(2,k+1))
    result = (sum(x!=0 for x in L), sum(x!=0 for x in R), *(len(s) for s in seen))
    assert result == (0,0,n,n), result
    return result

def certify_word(w, p=0):
    n = len(w)
    if p:
        ops = (lambda a,b:(a+b)%p, lambda a,b:(a-b)%p, lambda a,b:(a*b)%p)
        word = w + [(-v)%p for v in w]
    else:
        ops = (add,sub,mul)
        word = w + [-v for v in w]
    return [replay(word,k,*ops) for k in (2*n-5,2*n-4)]

def from_weights(z, p=0):
    trace_test(z,p)
    w = [1 if p else Q(1)]
    for v in z[:-1]:
        t = v*w[-1]
        w.append(pow(t,-1,p) if p else 1/t)
    assert (z[-1]*w[-1]+1)%p == 0 if p else z[-1]*w[-1] == -1
    return w

def blocks(b):
    return [v for a in b for v in (-1-a,a,1)]

def show(v):
    return ",".join(map(str,v))

def bad_primes(vals):
    return sorted({int(p) for x in map(Q,vals) for t in (abs(x.numerator),x.denominator)
                   for p in factorint(t)})

def affine(b):
    M, C = Q(1), Q(0)
    for a in b:
        m, c = -(1+a)/a, (1-a)/a
        M, C = m*M, m*C+c
    return M,C

def rational_orbit(z,x):
    seq = []
    for i,v in enumerate(z):
        if x is None or x in (0,-1):
            return seq, ("illegal input",i+1,str(x))
        seq.append(x)
        x = -1-v/x
    return seq, ("closed",) if x == seq[0] else ("not closed",str(x))

base = [Q(1),Q(-1,3)]
z6 = blocks(base)
trace_test(z6)
m,c = affine(base)
b6,status = rational_orbit(z6,(1-m)/c)
assert status == ("closed",)
assert b6 == list(map(Q,("-5/4","-13/5","-8/13","5/8","1/15","4")))
z18 = blocks(b6)
w18 = from_weights(z18)
print("Q n=18: z =",show(z18),"; w =",show(w18))
print("trace X^18; exceptional primes",bad_primes(z18+w18),
      "; replays [nonzero L, nonzero R, distinct L, distinct R]",certify_word(w18),flush=True)

m,c = affine(b6)
print("Q 18-weight affine return: slope, intercept =",m,c)
if m != 1 and c != 0:
    x0 = (1-m)/c
    orbit,status = rational_orbit(z18,x0)
    print("n=54: x0 =",x0,"; orbit =",show(orbit),"; status =",status)
    if status == ("closed",):
        z54 = blocks(orbit)
        w54 = from_weights(z54)
        print("trace X^54; exceptional primes",bad_primes(z54+w54),
              "; replays k=103,104",certify_word(w54),flush=True)
elif m == 1 and c == 0:
    for t in range(1,100):
        orbit,status = rational_orbit(z18,Q(t))
        if status == ("closed",):
            z54 = blocks(orbit)
            w54 = from_weights(z54)
            print("identity return, x0 =",t,"; trace X^54; replays",certify_word(w54))
            break
else:
    print("no permitted affine fixed point: only x=0 or infinity")

def carryless(a,b):
    v = 0
    while b:
        if b&1: v ^= a
        a <<= 1
        b >>= 1
    return v

# Bit i is the coefficient of a^i in F_2[a], without a field modulus.
word2 = ([2]+[1]*7+[3])*4
print("char 2 polynomial family; replays", [replay(word2,k,xor,xor,carryless) for k in (31,32)])
w3 = from_weights([1,2]*9,3)
print("char 3 w =",show(w3),"; trace X^18; replays",certify_word(w3,3),flush=True)

def orbit_search(p):
    z = [Q(v).numerator*pow(Q(v).denominator,-1,p)%p for v in z6]
    hits = []
    for s in range(1,p):
        for start in range(1,p-1):
            x = start
            b = []
            for v in z:
                if x in (0,p-1): break
                b.append(x)
                x = (-1-s*v*pow(x,-1,p))%p
            if len(b)==6 and x==start:
                hits.append((s,start,b))
    return hits

def polymul(f,g,p):
    h = [0]*(len(f)+len(g)-1)
    for i,u in enumerate(f):
        for j,v in enumerate(g):
            h[i+j] = (h[i+j]+u*v)%p
    return h

def peel(A,B,p):
    A,B = A[:],B[:]
    w = []
    for j in range(18,0,-1):
        a,b = (B,A) if j%2 else (A,[0]+B)
        if not a or not b or len(a)!=len(b): return
        t = a[-1]*pow(b[-1],-1,p)%p
        if not t: return
        w.append(t)
        for i,v in enumerate(b):
            a[i] = (a[i]-t*v)%p
        while a and not a[-1]: a.pop()
    if A==[1] and not B: return w[::-1]

def factor_search(p):
    rng = Random(18000+p)
    for attempt in range(1,2501):
        D = [1]+[rng.randrange(p) for _ in range(7)]+[rng.randrange(1,p)]
        A = D+[rng.randrange(1,p)]
        E = polymul(A,D,p)[1:]  # ascending (AD-1)/Y
        unit,fac = gf_factor(E[::-1],p,ZZ)
        candidates = [[1]]
        for f,e in fac:
            f = list(map(int,f[::-1]))
            old = candidates[:]
            for g in old:
                for _ in range(e):
                    g = polymul(g,f,p)
                    if len(g)>9: break
                    candidates.append(g)
        for b in candidates:
            if len(b)==9:
                w = peel(A,b,p)
                if w:
                    return attempt,D,A[-1],b,w
    raise RuntimeError(("no positive factorization in sample",p))

for p in (13,5):
    hits = orbit_search(p)
    print("F_%d scale/start census"%p, (p-1)*(p-2),"tested;",
          [(s,x) for s,x,_ in hits],"legal cyclic pairs")
    if hits:
        s,x,b = hits[0]
        z = [v%p for v in blocks(b)]
        w = from_weights(z,p)
        print("first: s,x,b =",s,x,b,"; trace X^18")
    else:
        attempt,D,a,b,w = factor_search(p)
        print("D-factorization draw",attempt,"D,a,b =",D,a,b)
        z = [pow(w[i]*w[i+1],-1,p) for i in range(17)]+[(-pow(w[0]*w[-1],-1,p))%p]
        trace_test(z,p)
    print("F_%d w ="%p,show(w),"; replays",certify_word(w,p),flush=True)
```
