```python
from math import comb, gcd
from functools import cache, reduce
from fractions import Fraction
import sympy as sp
from time import monotonic

# Stronger test on the same pencil: is G_0 in proper position with gamma(A_r)?
# If so, G_0-j*gamma(A_r) is real-rooted for EVERY real j, even outside
# the range of realizable prefixes. Test coefficientwise in the two free
# parameters using the Boolean corner h=s, b=r-s for the Newton expansion.

def trim(a):
    a = list(a)
    while len(a)>1 and a[-1]==0:
        a.pop()
    return tuple(a)

def lin(terms):
    q = [0]
    for f,p in terms:
        if f:
            if len(q)<len(p):
                q += [0]*(len(p)-len(q))
            for k,c in enumerate(p):
                q[k] += f*c
    return trim(q)

@cache
def mul(p,q):
    a = [0]*(len(p)+len(q)-1)
    for i,c in enumerate(p):
        for j,d in enumerate(q):
            a[i+j] += c*d
    return trim(a)

@cache
def W(d):
    if d<2:
        return ((-1)**d,)
    return lin([(-1,W(d-1)),(-1,(0,)+W(d-2))])

@cache
def B(i):
    if i==0:
        return (1,)
    return lin((-comb(i,k),mul(B(k),W(i-k))) for k in range(i))

@cache
def E(r):
    return lin((comb(r,k),mul(B(k),W(r-1-k))) for k in range(r))

@cache
def D(s,i,k):
    return lin([(-comb(k,l),mul(B(i+l),W(s+k-i-l))) for l in range(k+1)] +
               [(-comb(k,l),mul(D(s,i,l),W(k-l))) for l in range(k)])

def shifted(r,s):
    # First perform the binomial shift in h, then that in b.
    row = {}
    for k in range(r):
        pols = []
        for i in range(min(s,r-k)):
            p = mul(B(i+k),W(r-1-i-k))
            if s+k<r:
                p = lin([(1,p),(1,mul(D(s,i,k),W(r-1-s-k)))])
            pols.append(p)
        for a in range(len(pols)):
            row[a,k] = lin((comb(s,i-a),pols[i]) for i in range(a,len(pols)))
    return {(a,c):lin((comb(r-s,k-c),row[a,k])
                      for k in range(c,min(r-a,c+r-s+1)))
            for a in range(s) for c in range(r-a)}

t = sp.symbols("t")
def poly(p):
    return sp.Poly.from_list(p[::-1],gens=t,domain="ZZ")

def brackets(p,k):
    # Outward-round isolating intervals to dyadics, with common denominator.
    den = 1<<k
    rs = poly(p).intervals(eps=sp.Rational(1,4*den))
    br = []
    for (a,b),mult in reversed(rs):
        assert mult==1 and b<0
        lo,hi = int(sp.floor(-den*b)),int(sp.ceiling(-den*a))
        assert lo>0 and (not br or lo>br[-1][1])
        br.append((lo,hi))
    assert len(br)==len(p)-1
    return br

def sign_at(p,a,b,k):
    # Interval Horner, with exact denominator 2^(k*i) after i steps.
    lo = hi = p[-1]
    shift = 0
    for v in reversed(p[:-1]):
        shift += k
        off = v<<shift
        lo,hi = off-(b if hi>=0 else a)*hi,off-(a if lo>=0 else b)*lo
    return 1 if lo>0 else -1 if hi<0 else 0

def check_rank(r):
    e = E(r)
    m = (r-1)//2
    assert e[0]==1 and len(e)==m+1
    ks = [max(80,3*r)]
    boxes = {ks[0]:brackets(e,ks[0])}
    memo = {}
    total = prop = rev = mixed = equal = 0
    fails = []
    def classify(p):
        # Remove a multiple of E to detect proportional entries exactly;
        # divide by positive content to deduplicate without changing signs.
        v = lin([(1,p),(-p[0],e)])
        if v==(0,):
            return "equal"
        v = tuple(x//(g:=reduce(gcd,v)) for x in v) if False else v
        content = reduce(gcd,v)
        v = tuple(x//content for x in v)
        if v in memo:
            return memo[v]
        k = ks[0]
        while True:
            if k not in boxes:
                boxes[k] = brackets(e,k)
            sig = [(-1)**i * sign_at(v,a,b,k) for i,(a,b) in enumerate(boxes[k])]
            if 0 not in sig:
                break
            if k>=2*ks[0]:
                common = poly(v).gcd(poly(e))
                if common.degree()>0:
                    for i,(a,b) in enumerate(boxes[k]):
                        if not sig[i] and common.count_roots(-sp.Rational(b,1<<k),
                                                              -sp.Rational(a,1<<k)):
                            sig[i] = None
                    if 0 not in sig:
                        break
            k *= 2
        signs = set(sig)-{None}
        val = "proper" if signs=={1} else "reverse" if signs=={-1} else "mixed"
        memo[v] = val
        return val
    for s in range(2,r-1):
        ps = shifted(r,s)
        assert ps[0,0]==e
        for (a,c),p in ps.items():
            total += 1
            q = classify(p)
            prop += q=="proper"
            rev += q=="reverse"
            mixed += q=="mixed"
            equal += q=="equal"
            if q in ("reverse","mixed") and len(fails)<2:
                fails.append((s,a,c,p,q))
    print("r,total,proper,proportional,reverse,mixed,distinct nontrivial sign tests,exceptions:",
          r,total,prop,equal,rev,mixed,len(memo),fails,flush=True)
    return not (rev or mixed)

start = monotonic()
for r in range(5,37):
    ok = check_rank(r)
    if not ok and r>=16:
        break
    if monotonic()-start>210:
        print("stopping after complete rank",r,flush=True)
        break
```
