```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction
from math import comb, sqrt
from time import monotonic
import numpy as np

start = monotonic()
# Evaluate directly in the gamma basis at B. The gamma coefficients count
# maximal chains with prescribed descent sets, hence are at most 21! < B.
B = 1 << 96
J = [1, 1]
for e in range(2, 22):
    J.append(J[-1] - B * J[-2])
# J_e is (1+x+...+x^e)/(1+x)^e at t=x/(1+x)^2.
aug = [(-1)**(e+1)*J[e] for e in range(21)]
chow = [0] + [(-1)**(e+1)*J[e-1] for e in range(1,21)]

@cache
def subshapes(a):
    ct = sorted(Counter(a).items())
    out = []
    for counts in product(*(range(n+1) for _,n in ct)):
        take, leave, w = [], [], 1
        for (m,n),j in zip(ct, counts):
            take.extend([m]*j)
            leave.extend([m]*(n-j))
            w *= comb(n,j)
        out.append((tuple(take), tuple(leave), w))
    return out

@cache
def copies(factors):
    if not factors:
        return (1,)
    m, lo = factors[-1]
    if m < lo:
        return ()
    a = copies(factors[:-1])
    if not a:
        return ()
    b = [0]*(len(a)+m)
    for j in range(lo,m+1):
        w = comb(m,j)
        for i,v in enumerate(a):
            b[i+j] += w*v
    return tuple(b)

@cache
def transitions(d,o,h):
    # Core: parallel expansion with ordinary classes o and, if nonempty,
    # exceptional d-set h. Contract a nonempty cyclic complement in the core.
    total = sum(o)+sum(h)
    def rk(i,j):
        return min(d,i+j) - int(bool(h) and i==d and j==0)
    out = Counter()
    for X,H,wx in subshapes(h):
        for Y,O,wy in subshapes(o):
            i,j = len(X),len(Y)
            if not i+j:
                continue
            s = rk(i,j)
            loX = 1 + int(bool(i) and rk(i-1,j)<s)
            loY = 1 + int(bool(j) and rk(i,j-1)<s)
            pp = copies(tuple(sorted([(m,loX) for m in X]+[(m,loY) for m in Y])))
            if not pp:
                continue
            nd = d-s
            if nd == 0:
                no,nh,free = (),(),total
            else:
                free = sum(X)+sum(Y)
                if h and not j and i<d:
                    no,nh = O,H
                else:
                    no,nh = tuple(sorted(O+H)),()
                if nd == 1:
                    # An exceptional singleton is a loop after contraction.
                    free += sum(nh)
                    no,nh = (sum(no),),()
            for c,w in enumerate(pp):
                if w:
                    assert c>s
                    out[free-c,nd,no,nh,c-s] += wx*wy*w
    return tuple(out.items())

@cache
def entry(k,d,o,h,last=False):
    # k coloops of M, i.e. loops in its dual. A complement of size c
    # and core rank s gives a rank gap c-s. Props. 4.6-4.7 implement
    # kernel inversion with J_e on internal jumps, J_{e-1} on the last.
    if not (k or o or h):
        return 1
    edge = chow if last else aug
    ans = sum(comb(k,v)*edge[v]*entry(k-v,d,o,h) for v in range(1,k+1))
    if d:
        for (f,nd,no,nh,e),w in transitions(d,o,h):
            for v in range(k+1):
                ans += w*comb(k,v)*edge[e+v]*entry(k-v+f,nd,no,nh)
    return ans

def gamma(m,h):
    rest = list(m)
    for a in h:
        rest.remove(a)
    g = entry(0,4,tuple(rest),h,True)
    p = []
    for _ in range((sum(m)-5)//2+1):
        g,b = divmod(g,B)
        assert b <= 51090942171709440000  # 21!
        p.append(b)
    assert g==0 and p[0]>0 and p[-1]>0
    return tuple(p)

def evaluate(g,t):
    if t is None:  # signed leading coefficient at -infinity
        return (-1)**(len(g)-1)*g[-1]
    a,b = t.numerator,t.denominator
    return sum(c*a**j*b**(len(g)-1-j) for j,c in enumerate(g))

def Hcoeff(g,r):
    return tuple(sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)
                     if 0<=i-j<=r-1-2*j) for i in range(r))

def analyze(m):
    n,r = len(m),sum(m)-4
    g = gamma(m,())
    D = len(g)-1
    types = Counter(combinations(m,4))
    triples = Counter(combinations(m,3))
    use = {h:Counter(h[:j]+h[j+1:] for j in range(4)) for h in types}
    cap = {h:min([types[h]]+[triples[z]//u for z,u in use[h].items()]) for h in types}
    ds = {h:tuple(a-b for a,b in zip(gamma(m,h),g)) for h in types}

    def bound(t,sign):
        base = sign*evaluate(g,t)
        if base<=0:
            return None
        bad = {h:max(0,-sign*evaluate(v,t)) for h,v in ds.items()}
        # Bound the packing optimum in two ways. A triple can be used once.
        left = comb(n,3)//4
        cost = 0
        for h in sorted(types,key=bad.get,reverse=True):
            take = min(left,cap[h])
            cost += take*bad[h]
            left -= take
            if not left:
                break
        cover4 = sum(num*max((bad[h] for h in types if z in use[h]),default=0)
                     for z,num in triples.items())
        return Fraction(4*base-min(4*cost,cover4),4*base)

    roots = np.roots(list(reversed(g)))
    assert all(abs(z.imag)<1e-8 and z.real<0 for z in roots)
    roots = sorted(-float(z.real) for z in roots)
    seps, margins = [], []
    for j in range(D+1):
        if j==0:
            choices=[Fraction(0)]
        elif j==D:
            choices=[None]
        else:
            lo,hi = roots[j-1:j+1]
            choices = []
            for v in [sqrt(lo*hi)]+[lo*(hi/lo)**(a/32) for a in range(1,32)]:
                q = Fraction(v).limit_denominator(max(32,int(8/v)+1))
                if lo<float(q)<hi and -q not in choices:
                    choices.append(-q)
        for t in choices:
            margin = bound(t,(-1)**j)
            if margin is not None and margin>0:
                seps.append(t)
                margins.append(margin)
                break
        else:
            return False,j,g,ds
    return True,seps,min(margins),g,ds

counts=Counter()
failed=[]
worst=(Fraction(2),None)
for n in (8,9,10):
    for m in combinations_with_replacement((1,2,3),n):
        if not 9<=sum(m)-4<=17:
            continue
        result=analyze(m)
        if not result[0]:
            failed.append((m,result[1]))
            continue
        _,seps,margin,g,ds=result
        counts[n,'patterns']+=1
        counts[n,'types']+=len(ds)
        counts[n,'signs']+=len(seps)
        if margin<worst[0]:
            worst=(margin,(m,tuple(map(str,seps))))
        if m==(2,)*8:
            # All 14 affine planes in F_2^3, i.e. all four-sets of XOR zero.
            planes=[s for s in combinations(range(8),4) if s[0]^s[1]^s[2]^s[3]==0]
            assert len(planes)==14
            delta=ds[(2,)*4]
            gp=tuple(a+14*b for a,b in zip(g,delta))
            print("Steiner case: baseline, delta, 14-plane gamma, H*, separators:",
                  g,delta,gp,Hcoeff(gp,12),tuple(map(str,seps)),flush=True)
    print("n",n,"counts",[(k,counts[n,k]) for k in ('patterns','types','signs')],
          "failures so far",failed,"seconds",round(monotonic()-start,1),flush=True)
print("smallest certified signed-value / signed-baseline lower bound:",worst)
```
