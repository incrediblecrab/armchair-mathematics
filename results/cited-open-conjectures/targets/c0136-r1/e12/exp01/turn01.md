```python
from pathlib import Path
from tempfile import mkdtemp
import sys, shutil, time
work = Path(mkdtemp(prefix="liu_xu_51_"))
src = r'''
from functools import cache
from itertools import combinations_with_replacement
from collections import Counter
from math import comb, factorial, prod

def mink(g):
    z = 1
    for p in range(2, 2*g+2):
        if any(p % j == 0 for j in range(2, int(p**0.5)+1)):
            continue
        d = p-1
        while d <= 2*g:
            z *= p**(2*g//d)
            d *= p
    return z

T = list(map(mink, range(52)))
R = [[T[g]//(T[h]*T[g-h]) for h in range(g+1)] for g in range(52)]
C = [[comb(m,i) for i in range(m+1)] for m in range(151)]

def profiles(r):
    # The other m insertions are all tau_2. With r<=3 no exceptional
    # multiplicity can be a positive multiple of 5.
    good = [d for d in range(3,151) if d%5 in (1,2)]
    for A in combinations_with_replacement(good,r):
        m = 149-sum(d-1 for d in A)
        if m >= 0:
            yield m,A

@cache
def subsets(A):
    c = Counter()
    for mask in range(1<<len(A)):
        a = tuple(x for j,x in enumerate(A) if mask>>j&1)
        b = tuple(x for j,x in enumerate(A) if not (mask>>j&1))
        c[a,b] += 1
    return [(a,b,sum(x-1 for x in a),k) for (a,b),k in c.items()]

def split(q,g,m,A):
    # Ordered, labelled splits with q zeros on each component.
    s = 0
    for a,b,w,k in subsets(A):
        v = 0
        for i in range((q-w)%3, m+1, 3):
            h = (i+w+3-q)//3
            v += C[m][i]*R[g][h]*E(q,i,a)*E(q,m-i,b)
        s += k*v
    return s

@cache
def E(q,m,A):
    # T[g] times <tau_0^q tau_2^m prod_{d in A} tau_d>_g.
    w = m+sum(d-1 for d in A)
    g,rem = divmod(w+3-q,3)
    assert rem == 0 and g >= 0
    n = q+m+len(A)
    if g == 0:
        return factorial(n-3)//(2**m*prod(factorial(d) for d in A))
    if q > 1:
        s = m*(2*g+n-4)*E(q-1,m-1,A) if m else 0
        for j,d in enumerate(A):
            if d == 3:
                s += E(q-1,m+1,A[:j]+A[j+1:])
            else:
                s += E(q-1,m,tuple(sorted(A[:j]+(d-1,)+A[j+1:])))
        return s
    # Integrated first KdV: F_01 = F_00^2/2 + F_0000/12.
    # After dilaton the divisor on the left is 2g-2+n.
    num = (T[g]//T[g-1])*E(4,m,A) + 6*split(2,g,m,A)
    z,rem = divmod(num,12*(2*g-2+n))
    assert rem == 0
    return z

def hs(m,A):
    H = (T[51]//T[50])*E(2,m,A)
    S = split(1,51,m,A)
    return H,S

def v5(x):
    assert x
    v = 0
    while x%5 == 0:
        x //= 5
        v += 1
    return v

t = v5(T[51])
def exponent(X):
    return max(0,t-v5(X))
def unit(X):
    return (X//5**v5(X))*pow(T[51]//5**t,-1,125)%125
'''
(work/"calc.py").write_text(src)
sys.path.insert(0,str(work))
import calc as c
from collections import Counter
from math import factorial
print("workspace", work, "C++", shutil.which("g++"), flush=True)
print("profile counts r=0,1,2,3", [sum(1 for _ in c.profiles(r)) for r in range(4)], flush=True)
for g in (1,2,10,50):
    d = 3*g-1
    x = c.E(1,1,()) if d == 2 else c.E(1,0,(d,))
    assert x*24**g*factorial(g) == c.T[g]
for r in range(3):
    start = time.monotonic()
    hist = Counter()
    best = None
    for m,A in c.profiles(r):
        H,S = c.hs(m,A)
        X = H+S
        e = c.exponent(X)
        hist[e] += 1
        if best is None or e > best[0]:
            best = (e,m,A,c.unit(X))
        if e >= 25:
            print("TRIGGER",m,A,e,c.unit(X),flush=True)
    print("r",r,"exponent counts",sorted(hist.items()),"max example (e,m,A,unit mod 125)",best,
          "states",c.E.cache_info().currsize,"seconds",round(time.monotonic()-start,2),flush=True)
```
