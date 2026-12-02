```python
from functools import cache
from collections import Counter
from math import comb
from fractions import Fraction
import time, signal
import numpy as np
import sympy as sp

start = time.monotonic()
R = 19
W = ((4*comb(R+1, 2))**R).bit_length()+4
X = 1 << W
stride = W*(R+1)
t = sp.Symbol("t")

# A type (a,b,c) means two cliques with respectively a,b unmatched
# vertices and c matched pairs. Induced subgraphs stay in this class.
states = [(a,n-2*c-a,c) for n in range(R+1) for c in range(n//2+1)
          for a in range((n-2*c)//2+1)]
idx = {key:i for i,key in enumerate(states)}
def index(a,b,c):
    return idx[min(a,b),max(a,b),c]
size = [a+b+2*c for a,b,c in states]
conn = [n != 0 and (c>0 or a==0 or b==0)
        for (a,b,c),n in zip(states,size)]

splits = []
for a,b,c in states:
    parts = Counter()
    for u in range(a+1):
        for v in range(b+1):
            for h in range(c+1):
                for l in range(c-h+1):
                    for r in range(c-h-l+1):
                        z = index(u+l,v+r,h)
                        rest = index(a-u+r,b-v+l,c-h-l-r)
                        parts[z,rest] += (comb(a,u)*comb(b,v)*comb(c,h)*
                                          comb(c-h,l)*comb(c-h-l,r))
    assert sum(parts.values()) == 1 << (a+b+2*c)
    splits.append([(i,j,v) for (i,j),v in parts.items() if j])
print("induced types",len(states),"split terms",sum(map(len,splits)),flush=True)

# K = V^{-1} Z, V=(-x)^d, Z=(-1)^d. Both K^j and T=K^j V^{-1}
# are multiplicative on products of intervals. TV=K^j, TZ=K^(j+1)
# therefore require only lower intervals, never general matching quotients.
def step(kg,kf):
    ng = [0]*len(states)
    nf = [0]*len(states)
    Tgain = [0]*len(states)
    parts = []
    zparts = []
    vparts = []
    for s,n in enumerate(size):
        if not n:
            ng[s] = nf[s] = Tgain[s] = 1
            parts.append([1])
            zparts.append(1)
            vparts.append(1)
            continue
        P = [0]*(n+1)
        # P[k] sums products of T(graphic(block)) over partitions into k
        # connected blocks. Mark one of n vertices and distinguish its block.
        for i,j,w in splits[s]:
            if not conn[i]:
                continue
            fac = size[i]*w*parts[i][1]
            for k,v in enumerate(parts[j][1:],2):
                P[k] += fac*v
        for k in range(2,n+1):
            P[k],rem = divmod(P[k],n)
            assert rem == 0
        if conn[s]:
            properV = sum(((-1)**(k-1)*P[k]) << (W*(k-1)) for k in range(2,n+1))
            properZ = sum((-1)**(k-1)*P[k] for k in range(2,n+1))
            P[1] = kf[s]-properV
            nf[s] = P[1]+properZ
        parts.append(P)
        # For a nonzero complement of a zero set, the characteristic gain
        # weight of a k-block pattern is g^(n-k), with rank gap k.
        zparts.append(sum(((-1)**k*P[k]) << (stride*(n-k))
                          for k in range(1,n+1)))
        vparts.append(sum(((-1)**k*P[k]) << (stride*(n-k)+W*k)
                          for k in range(1,n+1)))
        vs = zs = 0
        for i,j,w in splits[s]:
            p = w*Tgain[i]
            vs += p*vparts[j]
            zs += p*zparts[j]
        Tgain[s] = kg[s]-vs
        ng[s] = Tgain[s]+zs
    return ng,nf

def gamma(history,n):
    # Direct inversion: H* = sum_{i=0}^n (K-delta)^i/(x-1)^i.
    h = 0
    den = 1
    v = history[:n+1]
    while v:
        inc,rem = divmod(v[0],den)
        assert not rem
        h += inc
        v = [b-a for a,b in zip(v,v[1:])]
        den *= X-1
    rows = [[0]*n for _ in range(n)]
    for j in range(n):
        for i in range(R+1):
            c = h & (X-1)
            if c >= X//2:
                c -= X
            h = (h-c) >> W
            if i < n:
                rows[i][j] = c
            else:
                assert not c
    assert h == 0 and rows == rows[::-1]
    out = []
    for i in range((n-1)//2+1):
        r = rows[i][:]
        for j,old in enumerate(out):
            w = comb(n-1-2*j,i-j)
            r = [a-w*b for a,b in zip(r,old)]
        out.append(r)
    return out

def at(rows,z):
    return [sum(c*z**i for i,c in enumerate(row)) for row in rows]

def sturm(cs):
    p = sp.Poly.from_list(cs[::-1],t,domain=sp.QQ).sqf_part()
    qs = p.sturm()
    def V(vs):
        v = [int(x) for x in vs if x]
        return sum(a!=b for a,b in zip(v,v[1:]))
    return (p.degree(),V([sp.sign(q.LC())*(-1)**q.degree() for q in qs]),
            V([sp.sign(q.TC()) for q in qs]),V([sp.sign(q.LC()) for q in qs]))

def shifted(cs,s):
    cs = list(cs)
    for i in range(len(cs)-1):
        for j in range(len(cs)-2,i-1,-1):
            cs[j] += s*cs[j+1]
    return cs

def proposal(cols):
    roots = []
    for cs in cols:
        rr = np.roots(np.array(cs[::-1],dtype=float)/max(map(float,map(abs,cs))))
        if len(rr)!=len(cs)-1 or max(abs(rr.imag))>1e-8 or max(rr.real)>=0:
            return None
        roots.append(sorted(rr.real))
    ans = []
    for i in range(len(roots[0])-1):
        a,b = max(r[i] for r in roots),min(r[i+1] for r in roots)
        if a>=b:
            return None
        q = 1
        while (b-a)*q < 8:
            q *= 2
        f = Fraction(round((a+b)*q/2),q)
        if not a<f<b:
            return None
        ans.append((f.numerator,f.denominator))
    return tuple(ans)

bank = {}
def test(cols,cuts):
    if not cuts:
        return False
    d = len(cols[0])-1
    assert len(cuts)==d-1 and all(p<0<q for p,q in cuts)
    assert all(p*v<u*q for (p,q),(u,v) in zip(cuts,cuts[1:]))
    tests = [tuple(c[0] for c in cols),tuple(c[-1] for c in cols)]
    for i,(p,q) in enumerate(cuts,1):
        w = [(-1)**(d-i)*p**k*q**(d-k) for k in range(d+1)]
        tests.append(tuple(sum(a*b for a,b in zip(w,c)) for c in cols))
    return all(cs[0]>0 and min(cs)>=0 for cs in tests)

def cert(rows,n):
    d = len(rows)-1
    for s in (0,1,2,4,8,16,32):
        cols = [c for c in zip(*(shifted(r,s) for r in rows)) if any(c)]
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
            for z in range(1,s):
                ss = sturm(at(rows,z))
                if ss != (d,d,0,0):
                    return ("inspect",z,ss)
            return (s,cuts)
    return ("inspect",[(z,sturm(at(rows,z))) for z in (1,2,3,7,32,1000,10**8)])

kg = [int(n==0) for n in size]
kf = [int(n<=1) for n in size]  # unused on disconnected graphics
histories = [[v] for v in kg]
counts = Counter()
class Limit(Exception):
    pass
def stop(sig,frame):
    raise Limit
signal.signal(signal.SIGALRM,stop)
signal.alarm(262)
try:
    for j in range(1,R+1):
        kg,kf = step(kg,kf)
        for s,v in enumerate(kg):
            histories[s].append(v)
        if j==3:
            assert at(gamma(histories[index(0,3,0)],3),1)==[6,6]
        if j<9:
            continue
        h = Counter()
        for s,(a,b,c) in enumerate(states):
            if size[s]!=j or min(a+c,b+c)==0:
                continue
            rows = gamma(histories[s],j)
            assert rows[0][0]==1 and rows[0][1]==comb(a+c,2)+comb(b+c,2)+c
            cs = cert(rows,j)
            h[cs[0]] += 1
            counts[j,cs[0]] += 1
            if cs[0]=="inspect":
                print("EXCEPTION",j,(a+c,b+c,c),cs,flush=True)
            if a==0 and b==j%2 and c==j//2 and j in (9,11,15,19):
                v = at(rows,2)
                if j==9:
                    assert v==[1913625,203015094,2006123040,3089526400,416505984]
                if j==11:
                    assert v==[299240865,92237272446,2322127291304,11091898155568,
                               10597113893120,1004888574720]
                print("maximum matching",j,"g=2 gamma",v,"Sturm",sturm(v),
                      "tail certificate",cs,flush=True)
        print("rank",j,"matching configurations by real tail origin",dict(h),
              "seconds",round(time.monotonic()-start,1),flush=True)
except Limit:
    print("time limit; only completed configurations count",flush=True)
finally:
    signal.alarm(0)
print("totals",dict(counts),"seconds",round(time.monotonic()-start,1))
```
