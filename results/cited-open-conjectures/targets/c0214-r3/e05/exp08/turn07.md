```python
from fractions import Fraction as Q
from math import comb, factorial
from random import Random

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def B(a,b):
    return Q(factorial(a-1)*factorial(b-1), factorial(a+b-1))

def slope(v):
    ans = Q(0)
    for k in range(1,len(v)):
        v = [b-a for a,b in zip(v,v[1:])]
        ans += Q((-1)**(k-1)*v[0], k)
    return ans

def det(M):
    n = len(M)
    if n == 0:
        return 1
    a = [row[:] for row in M]
    sign = old = 1
    for i in range(n-1):
        p = next((p for p in range(i,n) if a[p][i]), None)
        if p is None:
            return 0
        if p != i:
            a[p],a[i] = a[i],a[p]
            sign = -sign
        for j in range(i+1,n):
            for k in range(i+1,n):
                v = a[i][i]*a[j][k]-a[j][i]*a[i][k]
                assert v % old == 0
                a[j][k] = v//old
        old = a[i][i]
    return sign*a[-1][-1]

# Psi(f) = [t] sum_{m=0}^{t-1} f(m).
for a in range(26):
    for b in range(26):
        v = sum(Q((-1)**k*C(k,a)*C(a,k-b),k+1)
                for k in range(max(a,b),a+b+1))
        assert v == (-1)**(a+b)*B(a+1,b+1)
print("Bernoulli/binomial beta pairing: 676 exact product-basis checks.",flush=True)

def ideal_values(S,E):
    states = [()]
    for i,(l,e) in enumerate(zip(S,E)):
        states = [s+(v,) for s in states for v in range(1+(
            e-l+1 if not i else min(e-l+1,max(0,S[i-1]+s[-1]-l))))]
    ids = {s:j for j,s in enumerate(states)}
    sweeps = [[(j,ids[q]) for j,s in enumerate(states) if s[i]
               and (q:=s[:i]+(s[i]-1,)+s[i+1:]) in ids] for i in range(len(S))]
    f = [1]+[0]*(len(states)-1)
    out = [0]
    for _ in range(sum(e-s+1 for e,s in zip(E,S))):
        for edges in sweeps:
            for j,k in edges:
                f[j] += f[k]
        out.append(f[-1])
    return out

def verify(S,E,r):
    h = len(S)
    e = E+[h+r]
    vals = ideal_values(S+[h+1],e)
    M = E[0]
    d = len(vals)-1
    # Free path sources at (0,h+p),(0,h+q) with 1 <= p < q <= t+1.
    # After reversing the label order, their two columns are X(m),X(n), m>n.
    X = [[C(m+v-h-1,v-i) for i,v in enumerate(e,1)] for m in range(d+1)]
    pref = [0]*(h+1)
    U = {(i,j):0 for i in range(h+1) for j in range(i+1,h+1)}
    samples = [[] for _ in range(h+1)]
    cof = []
    for t,col in enumerate(X):
        K = [[C(t+v-s,v-s+1+k-i) for k,s in enumerate(S[:-1],1)]
             for i,v in enumerate(e,1)]
        total = 0
        for i,j in U:
            u = U[i,j] + col[i]*pref[j]-col[j]*pref[i]
            U[i,j] = u
            minor = det([row for a,row in enumerate(K) if a!=i and a!=j])
            signed = (-1)**(i+j+1)*minor
            total += signed*u
            if i==0:
                samples[j].append(u)
                if t==0:
                    cof.append(minor)
            elif t==0:
                assert minor == 0
        assert total == vals[t], (S,E,r,t,total,vals[t])
        pref = [a+b for a,b in zip(pref,col)]
    main = sum((B(h+l,M-h+1) for l in range(1,r)),Q(0))+2*B(h+r,M-h+1)
    assert cof[-1]==1 and (-1)**(h+1)*slope(samples[h])==main
    linear = main
    for j in range(2,h+1):
        a,b = M-j, E[j-1]-1
        val = -Q((b-a)*factorial(a)*factorial(b),factorial(a+b+2))
        assert (-1)**j*slope(samples[j-1])==val
        linear += cof[j-2]*val
    assert linear == slope(vals)
    return d+1,linear,tuple(cof)

n = 0
for w in range(3,10):
    num,v,cof = verify([9,7,5,5,5],[w+k for k in (8,7,6,5,4)],2)
    assert v == Q(120*factorial(w+3)*(w+22),factorial(w+10))
    n += num
    print("two-cell w",w,"unsigned minors T_2..T_6",cof,"linear",v,flush=True)

rng = Random(247)
for case in range(70):
    h = rng.randint(1,6)
    r = rng.randint(1,2)
    E = sorted([rng.randint(h+r,h+r+5) for _ in range(h)],reverse=True)
    S = [h]
    for i in range(h-2,-1,-1):
        S.append(rng.randint(S[-1],E[i+1]))
    S.reverse()
    num,v,cof = verify(S,E,r)
    n += num
print("Free-source determinants matched direct ideal counts at",n,
      "integer levels, covering every polynomial degree on all 77 shapes.",
      "Every signed two-column slope matched its beta formula.",flush=True)
```
