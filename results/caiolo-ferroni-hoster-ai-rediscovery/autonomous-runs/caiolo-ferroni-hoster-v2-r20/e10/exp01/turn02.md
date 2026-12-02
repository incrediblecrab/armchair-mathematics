```python
from math import comb, gcd
from functools import cache
from itertools import accumulate
from fractions import Fraction
from time import monotonic

# N_s^* is the rank-(n-3) truncation of B_s + U_{t-1,t}, t=n-s.
# Below the truncation top, a flat either contains the entire t-set,
# or meets it in at most t-2 points and has Boolean lower interval.
@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def row(r, terms, chow):
    # F = L^-1; H = F Z. At the top, eliminating F_top for H
    # shortens the signed geometric sum by one monomial.
    out = [0]*(r+2)
    for k,m,p in terms:
        d = r-k
        c = m if d%2 else -m
        width = d+1-int(chow)
        for j,v in enumerate(p):
            u = c*v
            out[j] += u
            out[j+width] -= u
    p = tuple(accumulate(out))[:r+1-int(chow)]
    assert p == p[::-1]
    return p

@cache
def boolean(r):
    if not r:
        return (1,)
    return row(r, ((k,C(r,k),boolean(k)) for k in range(r)), False)

def terms(a,t,r):
    for k in range(r):
        h = k-t+1
        b = C(a+t,k)-t*C(a,h)-C(a,h-1)
        if b:
            yield k,b,boolean(k)
        if C(a,h):
            yield k,C(a,h),product(h,t)

@cache
def product(a,t):
    if t <= 2:
        return boolean(a+t-1)
    r = a+t-1
    return row(r,terms(a,t,r),False)

def gamma(n,s):
    r = n-3
    p = list(row(r,terms(s,n-s,r),True))
    g = []
    for i in range((r-1)//2+1):
        v = p[i]
        g.append(v)
        for j in range(r-2*i):
            p[i+j] -= v*C(r-1-2*i,j)
    assert not any(p)
    return tuple(g)

def ev(p,a,b):
    # b^deg(p) p(-a/b), exactly
    v, power = p[-1], 1
    for c in reversed(p[:-1]):
        power *= b
        v = -a*v + c*power
    return v

def grid(n,m):
    pts = []
    for e in range(-n-6,2*n.bit_length()+4):
        for j in range(m,2*m):
            a,b = j << max(e,0), m << max(-e,0)
            h = gcd(a,b)
            pts.append((a//h,b//h))
    return pts

def test(n,g,m):
    P, pairs = g[2], C(n,2)
    d = len(P)-1

    def accepted(values,sgn):
        # For each longest size l, minimize the signed value over all
        # remaining conditional sizes 2 <= s <= min(l,n-l+1).
        v = [sgn*q for q in values]
        worst = [0]*n
        best_num,best_den = 0,1
        for s in range(2,n):
            u,w = v[s]-v[2],C(s,2)
            if u*best_den < best_num*w:
                worst[s] = s
                best_num,best_den = u,w
            else:
                worst[s] = worst[s-1] or 2
        ok = set()
        for l in range(2,n):
            s = worst[min(l,n-l+1)]
            if C(s,2)*v[l]+(pairs-C(l,2))*(v[s]-v[2]) > 0:
                ok.add(l)
        return ok

    all_l = set(range(2,n))
    for k in (0,-1):
        if accepted([0,0]+[g[s][k] for s in range(2,n)],1) != all_l:
            return False,False,("endpoint",k)

    pts = grid(n,m)
    bands = []
    for i,(a,b) in enumerate(pts):
        u = ev(P,a,b)
        if u == 0:
            continue
        sign = 1 if u>0 else -1
        if not bands or bands[-1][0] != sign:
            bands.append((sign,[]))
        bands[-1][1].append(i)
    if len(bands) != d+1:
        return False,False,("uniform grid bands",len(bands),d+1)

    joint, chosen, missed = True, [], []
    for j,(sign,indices) in enumerate(bands[1:-1],1):
        union, common = set(), None
        mid = indices[len(indices)//2]
        for i in sorted(indices,key=lambda i: abs(i-mid)):
            a,b = pts[i]
            ok = accepted([0,0]+[ev(g[s],a,b) for s in range(2,n)],sign)
            union.update(ok)
            if ok == all_l:
                common = (a,b)
                break
        if common is None:
            joint = False
        if union != all_l:
            missed.append((j,sorted(all_l-union)))
        chosen.append(common)
    return joint,not missed,(chosen if joint else missed)

start = monotonic()
done, joint_ns, nonjoint = [], [], []
for n in range(6,121):
    g = {s:gamma(n,s) for s in range(2,n)}
    assert g[2][0] == C(n-1,3)
    if n == 8:
        assert g[2] == (35,559,323)
        assert tuple(15*a+28*(b-a) for a,b in zip(g[2],g[6])) == (-35,-99,141)
    for m in (8,24,64):
        joint,by_l,detail = test(n,g,m)
        if joint:
            break
    if by_l:
        done.append(n)
    if joint:
        joint_ns.append(n)
    else:
        nonjoint.append((n,by_l,detail))
    if n in (8,16,24) and joint:
        print("n",n,"global separators",[-Fraction(a,b) for a,b in detail],flush=True)
    if not joint or n%10 == 0:
        print("n",n,"global",joint,"by longest",by_l,
              "uncovered",detail if not by_l else [],"elapsed",round(monotonic()-start,1),flush=True)
    if not by_l or monotonic()-start > 215:
        break
print("through",n,"global passes",len(joint_ns),"fixed-longest passes",len(done),
      "exceptions",nonjoint,flush=True)
```
