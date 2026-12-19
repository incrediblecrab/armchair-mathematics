```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb
import hashlib
import numpy as np

n, lam, focus, rect = 15, (10, 5), (6, 4, 3, 2), (5, 5, 5)
N, R, w = 55, 5, 160
B = 1 << w

def parts(s, cap):
    if not s:
        yield ()
    for a in range(min(s, cap), 0, -1):
        for p in parts(s-a, a):
            yield (a,) + p

def dom(a, b):
    return all(sum(a[:i]) >= sum(b[:i]) for i in range(1, max(len(a), len(b))+1))

@cache
def strips(a):
    if not a:
        return ()
    return tuple(tuple(i for i in v if i) for v in
                 product(*(range(y, x+1) for x, y in zip(a, a[1:]+(0,))))
                 if v != a)

def fac(x, i, j, inverse=False):
    if i == 0:
        assert j > 0 and not inverse
        x -= x << (w*j)
        return
    while i < len(x):
        y = x[:-i] << (w*j) if j else x[:-i].copy()
        if not inverse:
            x[i:] -= y
            break
        x[i:] += y
        i, j = 2*i, 2*j

def vec(one=False):
    v = np.zeros(N+1, dtype=object)
    v[0] = int(one)
    return v

@cache
def legs(a, c):
    return sum(i >= c for i in a)

# Independent route: Macdonald P branching in the original X alphabet.
# psi_{a/b} = prod_{s in R_{a/b} minus C_{a/b}} b_b(s)/b_a(s).
@cache
def psi(a, b):
    f = Counter()
    for i, h in enumerate(b):
        if a[i] == h:
            continue
        for c in range(1, h+1):
            if legs(a,c) != legs(b,c):
                continue
            l = legs(b,c)-i-1
            f[h-c, l+1] += 1
            f[a[i]-c+1, l] += 1
            f[h-c+1, l] -= 1
            f[a[i]-c, l+1] -= 1
    return tuple((i,j,m) for (i,j),m in f.items() if m)

@cache
def mac_monom(a, content):
    if not content:
        assert not a
        return vec(True)
    ans = vec()
    for b in strips(a):
        if sum(b) != sum(content[:-1]) or not dom(b, content[:-1]):
            continue
        v = mac_monom(b, content[:-1]).copy()
        for i,j,m in psi(a,b):
            for _ in range(abs(m)):
                fac(v,i,j,m<0)
        ans += v
    return ans

@cache
def stripbits(a,b):
    return (0,) + tuple(legs(a,j)-legs(b,j) for j in range(1,a[0]+1)) + (0,)

@cache
def hl_monom(a, content):
    if not content:
        assert not a
        return 1
    total = 0
    for b in strips(a):
        if sum(b) != sum(content[:-1]) or not dom(b, content[:-1]):
            continue
        d = stripbits(a,b)
        v = hl_monom(b,content[:-1])
        for j in range(1,a[0]+1):
            if d[j] == 0 and d[j+1] == 1:
                v *= 1 - (1 << (w*b.count(j)))
        total += v
    return total

test = [mu for mu in parts(n,n) if dom(lam,mu) and (len(mu)<=3 or mu==focus)]
needed = [b for b in parts(n,n) if dom(lam,b) and any(dom(b,mu) for mu in test)]
direct = {}
for b in needed:  # decreasing lex order extends dominance
    v = mac_monom(lam,b).copy()
    for i,h in enumerate(lam):
        for c in range(1,h+1):
            fac(v,h-c,legs(lam,c)-i)
    assert hl_monom(b,b) == 1
    for a,u in direct.items():
        if dom(a,b):
            v -= hl_monom(a,b)*u
    direct[b] = v

# Cauchy route: Q_mu on the alphabet X=(1+u)/(1-q); H=qX+1.
@cache
def alph(a):
    V = np.zeros((R+1,N+1),dtype=object)
    W = V.copy()
    if not a:
        V[0,0]=1
        return V,V
    s=sum(a)
    for b in strips(a):
        m=sum(b)
        T,H=alph(b)
        d=stripbits(a,b)
        weight=1
        for c in range(1,a[0]+1):
            if d[c] and not d[c+1]:
                weight *= 1-(1<<(w*a.count(c)))
        V[:,m:] += weight*T[:,:N+1-m]
        if s-m<=R:
            W[s-m:] += weight*H[:m-s]
    T=V+W
    h=s
    while h<=N:
        T[:,h:] += T[:,:-h].copy()
        h*=2
    return T,T-W

def cauchy(mu):
    T=alph(mu)[0].copy()
    for r in range(R):
        m=n-2*r
        for e in range(1,R-r+1):
            v=T[r].copy()
            for h in range(e):
                fac(v,m-e+1+h,0)
                fac(v,h,1)
                fac(v,h+1,0,True)
                fac(v,m-e+h,1,True)
            T[r+e] -= v
    v=T[R].copy()
    for i,h in enumerate(lam):
        for c in range(1,h+1):
            fac(v,h-c+1,legs(lam,c)-i-1)
    return v

def terms(packed):
    for i,z in enumerate(packed):
        j=0
        while z:
            a=z % B
            if a>=B//2: a-=B
            if a:
                yield i,j,a
            z=(z-a)//B
            j+=1

assert len(test)==19
for mu in test:
    assert np.array_equal(cauchy(mu),direct[mu]), mu
print("Entrywise bivariate equality: all 18 dominated targets with at most three parts,"
      " plus (6,4,3,2); source (10,5).")

A=list(terms(direct[focus]))
lo=min(i for i,j,a in A)
lowrow=[a for i,j,a in A if i==lo]
assert lo==6 and lowrow==[2,-9,16,-14,6,-1]
def coeff(k,d):
    return sum(a*comb(d-k*i-j+14,14) for i,j,a in A if k*i+j<=d)
assert coeff(2,69)==26825911724
assert coeff(31,953)==296952530987843073927
rectA=list(terms(direct[rect]))
assert sum(a*comb(1605-30*i-j+14,14) for i,j,a in rectA if 30*i+j<=1605)==7649649455461
print("Focus numerator: terms, negative terms, degrees, lowest q-row:",
      len(A),sum(a<0 for i,j,a in A),(max(i for i,j,a in A), max(j for i,j,a in A)),lo,lowrow)
print("Focus independent coefficients: [t^69] at k=2 =",coeff(2,69),
      "; [t^953] at k=31 =",coeff(31,953))
print("Focus SHA-256, encoded as increasing (q_degree,t_degree) ASCII lines 'i,j,a\\n':",
      hashlib.sha256("".join(f"{i},{j},{a}\n" for i,j,a in A).encode("ascii")).hexdigest())
```
