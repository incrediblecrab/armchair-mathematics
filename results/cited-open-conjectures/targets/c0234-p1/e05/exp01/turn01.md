```python
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, prod
import sympy as sp
import numpy as np

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def red(x, p):
    return x % p if p else x

def div(a, b, p):
    return a * pow(int(b), -1, p) % p if p else Q(a, b)

def axpy(a, t, b, shift, p):
    v = list(a) + [0] * max(0, len(b) + shift - len(a))
    for i, x in enumerate(b, shift):
        v[i] = red(v[i] + t*x, p)
    return trim(v)

def mul(a, b, p):
    v = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    return trim([red(x, p) for x in v])

def qr(a, b, p):
    assert b
    a = trim(list(a))
    q = [0] * max(0, len(a)-len(b)+1)
    while len(a) >= len(b):
        i = len(a)-len(b)
        q[i] = div(a[-1], b[-1], p)
        a = axpy(a, -q[i], b, i, p)
    return trim(q), a

def peel(A, B, C, D, p):
    # B,C store the off-diagonal entries after removing X; Y=X^2.
    w = []
    for j in range(11, 0, -1):
        if j % 2:
            if len(A) != j//2+1 or len(B) != len(A):
                return
            t = div(B[-1], A[-1], p)
            B, D = axpy(B, -t, A, 0, p), axpy(D, -t, C, 1, p)
        else:
            if len(A) != j//2+1 or len(B) != j//2:
                return
            t = div(A[-1], B[-1], p)
            A, C = axpy(A, -t, B, 1, p), axpy(C, -t, D, 0, p)
        w.append(t)
    if (A, B, C, D) == ([1], [], [], [1]):
        return w[::-1]

def full(w, h, p):
    return w + [red(x*h, p) if i%2 else div(x, h, p)
                for i, x in enumerate(w)]

def replay(word, p, k):
    assert len(word) == 22 and all(word)
    L, R = [0]*(k+1), [0]*(k+1)
    visited = set()
    for j, t in enumerate(word):
        V = R if j%2 else L
        V[0] = red(V[0]+t, p)
        for i in range(2,k+1):
            rhs = R[0]*L[i-2] if i%4 >= 2 else L[0]*R[i-2]
            V[i] = red(rhs-(L[i] if j%2 else R[i]), p)
            if i == 2 and not j%2:
                L[1] = L[2]
        assert L[1] == L[2] and R[1] == 0
        assert all(red(L[i]+R[i]-(R[0]*L[i-2] if i%4>=2 else L[0]*R[i-2]),p)==0
                   for i in range(2,k+1))
        visited.add((j%2,tuple(V)))
    assert not any(L+R) and len(visited)==22

def lift(b, p):
    h = red(b+1, p)
    if not b or not h or not red(b+2,p):
        return
    # In z=Y-1, the coefficient of z^j changes by -(b+2) times c_j.
    T = [comb(5,i) for i in range(6)]
    s = [1]
    for j in range(1,5):
        d = axpy([b*x for x in T], -h, s, 0, p)
        e = mul([1,1],mul(s,d,p),p)
        s.append(div(e[j] if j<len(e) else 0, red(b+2,p), p))
    c = trim([red(sum(s[i]*comb(i,j)*(-1)**(i-j) for i in range(j,5)),p)
              for j in range(5)])
    A = [red((-1)**i*T[i],p) for i in range(6)]
    B = axpy([0]*5+[b], -h, c, 0, p)
    F = axpy([1],1,mul(c,B,p),1,p)
    D, rem = qr(F,A,p)
    assert not rem
    w = peel(A,B,c,D,p)
    if w:
        return c,D,w,full(w,h,p)

seeds = []
exception = 0
for b in sorted({Q(a,d) for a in range(-10,11) for d in range(1,7)} - {0,-1,-2},
                key=lambda v:(abs(v.numerator)+v.denominator,v)):
    result = lift(b,0)
    if not result:
        continue
    c,D,w,word = result
    for k in (17,18):
        replay(word,0,k)
    bad = prod(abs(x.numerator)*x.denominator for x in word)
    exception = gcd(exception,bad)
    seeds.append((sum(x.numerator.bit_length()+x.denominator.bit_length() for x in w),
                  b,c,D,w,bad))
print("rational successes",len(seeds),"common bad primes",list(sp.factorint(exception)) if exception else None)
if seeds:
    _,b,c,D,w,bad = min(seeds)
    print("short rational seed: b",b,"c",list(map(str,c)),"D",list(map(str,D)),
          "w",list(map(str,w)), "bad primes",list(sp.factorint(bad)))
    remaining = set(sp.factorint(bad))
    for _,b,c,D,w,bad in sorted(seeds):
        covered = {p for p in remaining if bad%p}
        if covered:
            print("supplement b",b,"covers",sorted(covered))
            remaining -= covered

for p in (5,7,11,13,17,19):
    ok = []
    for b in range(1,p):
        z = lift(b,p)
        if z:
            for k in (17,18):
                replay(z[-1],p,k)
            ok.append(b)
    print("repeated-root field",p,"legal nonsingular b",ok)

# Unrestricted F7 census. Test every monic quartic c against every monic
# quintic P with P(0)!=0; A=P/P(0). For fixed (P,c), g is unique if it exists.
p = 7
cs = [list(v)+[1] for v in product(range(p),repeat=4)]
Hs = [axpy([],1,mul(c,axpy([0]*5+[1],-1,c,0,p),p),1,p) for c in cs]
H = np.array(Hs,dtype=np.int16)
indices = np.arange(len(cs))
counts = [0,0,0,0]
first = None
def pgcd(a,b):
    while b:
        a,b = b,qr(a,b,p)[1]
    return a

for v in product(range(p),repeat=5):
    if not v[0]:
        continue
    P = list(v)+[1]
    A = [div(x,P[0],p) for x in P]
    # rows represent Y^i mod P, i=5,...,10
    rows = []
    row = [0,0,0,0,1]
    for i in range(5,11):
        lead = row[-1]
        row = [(x-lead*y)%p for x,y in zip([0]+row[:4],v)]
        rows.append(row)
    T = np.array(rows,dtype=np.int16)
    ix = indices
    for j in (4,3,2,1):
        ix = ix[(H[ix,j]+H[ix,5:]@T[:,j])%p == 0]
        if not len(ix):
            break
    dP = pgcd(P,trim([i*P[i]%p for i in range(1,6)]))
    for ii in ix:
        i = int(ii)
        r = int((H[i,0]+H[i,5:]@T[:,0])%p)
        if not r:
            continue
        g = div(-1,r,p)
        c = cs[i]
        B = axpy([0]*5+[g],-g,c,0,p)
        D, rem = qr(axpy([1],g,Hs[i],0,p),A,p)
        assert not rem
        singular_repeated = len(dP)>1 and len(pgcd(dP,axpy([0]*5+[1],-2,c,0,p)))>1
        counts[0] += 1
        counts[1] += singular_repeated
        w = peel(A,B,c,D,p)
        if w:
            counts[2] += 1
            counts[3] += singular_repeated
            word = full(w,g,p)
            for k in (17,18):
                replay(word,p,k)
            if first is None:
                first = (A,c,g,D,word[:11],word[11:])
print("F7 unrestricted: (factorizations, singular at repeated factor, legal, legal singular)",counts)
print("F7 first (A,c,g,D,half,tail), ascending coefficients:",first)
```
