```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, prod
import signal
import time
import numpy as np
import sympy as sp

start = time.monotonic()
R = 21
W = ((4*comb(R+1, 2))**R).bit_length()+4
X = 1 << W
t = sp.Symbol("t")

# Matching graph with a,b unmatched vertices and c matched pairs.
states = [(a,n-2*c-a,c) for n in range(R+1) for c in range(n//2+1)
          for a in range((n-2*c)//2+1)]
idx = {s:i for i,s in enumerate(states)}
def index(a,b,c):
    return idx[min(a,b),max(a,b),c]
size = [a+b+2*c for a,b,c in states]
components = [int(a+b+2*c>0)+int(c==0 and a*b>0) for a,b,c in states]

# Multiplication below is subset convolution on induced subgraphs.
# In a marked convolution sum, |U| distinguishes a vertex of U.
splits = []
for a,b,c in states:
    n = a+b+2*c
    counts = Counter()
    for u in range(a+1):
        for v in range(b+1):
            for h in range(c+1):
                for l in range(c-h+1):
                    for r in range(c-h-l+1):
                        i = index(u+l,v+r,h)
                        if components[i]!=1 or size[i]==n:
                            continue
                        j = index(a-u+r,b-v+l,c-h-l-r)
                        counts[i,j] += (size[i]*comb(a,u)*comb(b,v)*comb(c,h)*
                                        comb(c-h,l)*comb(c-h-l,r))
    splits.append([(i,j,w) for (i,j),w in counts.items()])

# K=(chi^rev)^sgn=V^{-1}Z. C_j(S)=(-x)^comp(S) K_graphic(G[S])^j
# where powers of K are incidence convolution powers. If T_j is the
# restriction of K_graphic^j V^{-1} to connected induced graphs, then
# C_j=exp_*(-x T_j), C_{j+1}(S)=x^comp(S) exp_*(-T_j)(S).
# For the gain matroid, taking the zero set out by subset convolution
# gives K_gain^(j+1) = K_gain^j * exp_*((x-1)g^(|S|-1)T_j(S)).
# Hence [g^(n-k)]K_gain^j=(x-1)^k times the k-block partition sum
# with block weight B_j=sum_{l<j} T_l. This avoids bivariate products.
C = [(-X)**n if n==o else 0 for n,o in zip(size,components)]
B = [0]*len(states)
hist = [[None] for s in states]

def advance():
    global C
    T = [0]*len(states)
    D = [1]+[0]*(len(states)-1)
    new = [1]+[0]*(len(states)-1)
    parts = [[1]]
    for s in range(1,len(states)):
        n,o = size[s],components[s]
        transitions = splits[s]
        if o==1:
            v = sum(w*T[i]*C[j] for i,j,w in transitions)
            T[s],rem = divmod(-n*(C[s] >> W)-v,n)
            assert rem==0 and (C[s] & (X-1))==0
        v = sum(w*T[i]*D[j] for i,j,w in transitions)
        D[s],rem = divmod(-n*T[s]-v,n)
        assert not rem
        new[s] = D[s] << (W*o)
        B[s] += T[s]
        P = [0]*(n+1)
        P[1] = B[s]
        for i,j,w in transitions:
            v = w*B[i]
            q = parts[j]
            for k in range(components[j],len(q)):
                P[k+1] += v*q[k]
        for k in range(2,n+1):
            P[k],rem = divmod(P[k],n)
            assert not rem
        parts.append(P)
        hist[s].append(P)
    C = new

@cache
def inversion_weights(n):
    return [sum((-1)**(i-j)*comb(i,j)*(X-1)**(n-i) for i in range(j,n+1))
            for j in range(1,n+1)]

def gamma(s):
    n = size[s]
    rows = [[0]*n for _ in range(n)]
    w = inversion_weights(n)
    # H* = sum_i (K-delta)^i/(x-1)^i; clear denominators before
    # taking the finite differences in incidence powers K^j.
    for k in range(1,n+1):
        h, rem = divmod(sum(u*p[k] for u,p in zip(w,hist[s][1:])),(X-1)**(n-k))
        assert not rem
        for i in range(n):
            z = h & (X-1)
            if z>=X//2:
                z -= X
            rows[i][n-k] = z
            h = (h-z) >> W
        assert h==0
    assert rows==rows[::-1]
    a,b,c = states[s]
    for g in (1,2,7):
        # (-g)^n times the chromatic polynomial evaluated at -1/g,
        # by inclusion-exclusion on the matching edges.
        expected = prod(1+i*g for i in range(a+c))*sum(
            comb(c,k)*g**k*prod(1+i*g for i in range(k,b+c)) for k in range(c+1))
        assert sum(z*g**j for j,z in enumerate(rows[0]))==expected
    result = []
    for i in range((n-1)//2+1):
        row = rows[i][:]
        for j,r in enumerate(result):
            v = comb(n-1-2*j,i-j)
            row = [a-v*b for a,b in zip(row,r)]
        result.append(row)
    return result

def at(rows,z):
    return [sum(v*z**i for i,v in enumerate(r)) for r in rows]

def sturm(cs):
    f = sp.Poly.from_list(cs[::-1],t,domain=sp.QQ).sqf_part()
    chain = f.sturm()
    def V(vs):
        v = [int(z) for z in vs if z]
        return sum(a!=b for a,b in zip(v,v[1:]))
    return (f.degree(),V([sp.sign(q.LC())*(-1)**q.degree() for q in chain]),
            V([sp.sign(q.TC()) for q in chain]),V([sp.sign(q.LC()) for q in chain]))

def shift(row,s):
    cs = list(row)
    if s:
        for i in range(len(cs)-1):
            for j in range(len(cs)-2,i-1,-1):
                cs[j] += s*cs[j+1]
    return cs

def proposal(cols):
    roots = []
    for c in cols:
        rr = np.roots(np.array(c[::-1],dtype=float)/max(map(float,map(abs,c))))
        if len(rr)!=len(c)-1 or max(abs(rr.imag))>1e-8 or max(rr.real)>=0:
            return None
        roots.append(sorted(rr.real))
    cuts = []
    for i in range(len(roots[0])-1):
        a,b = max(r[i] for r in roots),min(r[i+1] for r in roots)
        if a>=b:
            return None
        q = 1
        while (b-a)*q<8:
            q *= 2
        f = Fraction(round((a+b)*q/2),q)
        if not a<f<b:
            return None
        cuts.append((f.numerator,f.denominator))
    return tuple(cuts)

@cache
def cutweights(d,cuts):
    assert len(cuts)==d-1 and all(p<0<q for p,q in cuts)
    assert all(p*v<u*q for (p,q),(u,v) in zip(cuts,cuts[1:]))
    return [tuple((-1)**(d-i)*p**k*q**(d-k) for k in range(d+1))
            for i,(p,q) in enumerate(cuts,1)]

def test(cols,cuts):
    if not cuts:
        return False
    tests = [tuple(c[0] for c in cols),tuple(c[-1] for c in cols)]
    for w in cutweights(len(cols[0])-1,cuts):
        tests.append(tuple(sum(a*b for a,b in zip(w,c)) for c in cols))
    return all(cs[0]>0 and min(cs)>=0 for cs in tests)

bank = {}
def certify(n,rows):
    for s in (0,1,2,4,8,16,32):
        cols = [c for c in zip(*(shift(row,s) for row in rows)) if any(c)]
        bs = bank.setdefault((n,s),[])
        cuts = next((cs for cs in bs if test(cols,cs)),None)
        if not cuts:
            for sample in ((cols[0],cols[-1]),cols,(cols[-1],)):
                cs = proposal(sample)
                if test(cols,cs):
                    cuts = cs
                    bs.append(cs)
                    break
        if cuts:
            d = len(rows)-1
            for z in range(1,s):
                ans = sturm(at(rows,z))
                if ans!=(d,d,0,0):
                    return ("inspect",z,ans)
            return (s,cuts)
    return ("inspect",[(z,sturm(at(rows,z))) for z in (1,2,3,7,32,1000,10**8)])

class Limit(Exception):
    pass
def stop(sig,frame):
    raise Limit
signal.signal(signal.SIGALRM,stop)
signal.alarm(260)
print("induced types",len(states),"proper marked split terms",sum(map(len,splits)),flush=True)
totals = Counter()
try:
    for n in range(1,R+1):
        advance()
        if n==3:
            assert at(gamma(index(0,3,0)),1)==[6,6]
        if n<9:
            continue
        outcome = Counter()
        for s,(a,b,c) in enumerate(states):
            if size[s]!=n or min(a+c,b+c)==0:
                continue
            rows = gamma(s)
            res = certify(n,rows)
            outcome[res[0]] += 1
            totals[res[0]] += 1
            if res[0]=="inspect":
                print("EXCEPTION",n,(a+c,b+c,c),res,flush=True)
            if a==0 and b==n%2 and c==n//2 and n in (9,11,15,19,21):
                v = at(rows,2)
                if n==9:
                    assert v==[1913625,203015094,2006123040,3089526400,416505984]
                if n==11:
                    assert v==[299240865,92237272446,2322127291304,11091898155568,
                               10597113893120,1004888574720]
                print("maximum matching",n,"gamma at 2",v,"Sturm",sturm(v),
                      "tail certificate",res,flush=True)
        print("rank",n,"configurations by tail origin",dict(outcome),
              "seconds",round(time.monotonic()-start,1),flush=True)
except Limit:
    print("time limit; only completed configurations count",flush=True)
finally:
    signal.alarm(0)
print("totals",dict(totals),"seconds",round(time.monotonic()-start,1))
```
