```python
from functools import cache
from fractions import Fraction
from math import comb, factorial
from time import monotonic

start = monotonic()
N = 48
C = [tuple(comb(i,j) for j in range(i+1)) for i in range(N+1)]
w = (factorial(N) << N).bit_length() + 1
B = 1 << w
mask = B-1

def rank(c,s,q):
    return min(3 if q >= 2 or (q and s) else 2, (c > 0) + s + q)

@cache
def core(c,s,q):
    k = rank(c,s,q)
    if c and rank(c-1,s,q) < k: return core(c-1,s,q)
    if s and rank(c,s-1,q) < k: return core(c,s-1,q)
    if q and rank(c,s,q-1) < k: return core(c,s,q-1)
    return c,s,q

def gamma(h):
    D = len(h)-1
    g = []
    for k in range(D//2+1):
        g.append(h[k]-sum(v*C[D-2*i][k-i] for i,v in enumerate(g)))
    return tuple(g)

# One exceptional private branch s and q ordinary singleton branches.
# Binomial transforms over each coordinate give the sums over actual subsets.
def make_table():
    table, folded = {}, []
    for c in range(N+1):
        rows, plane = [], []
        for s in range(N-c+1):
            row, full, raw = [], [], []
            for q in range(N-c-s+1):
                u=v=us=vs=0
                for (a,y),z in zip(raw,C[q]):
                    u += a*z; v += y*z
                for prev,z in zip(rows,C[s]):
                    a,y = prev[q]
                    us += a*z; vs += y*z
                if core(c,s,q) == (c,s,q):
                    a0,y0 = u+us,v+vs
                    for prev,z in zip(folded,C[c]):
                        a,y = prev[s][q]
                        a0 += z*a; y0 += z*y
                    r = c+s+q-rank(c,s,q)
                    shift = w*(N-r)
                    # Invert L H=Z at x=B with signed A=(-1)^r H(B).
                    a, rem = divmod((mask << (w*r))+a0-((y0 >> shift) << w), mask)
                    assert rem == 0
                    y = a << shift
                    e = (-1)**r*a
                    h = tuple((e >> (w*i)) & mask for i in range(max(1,r)))
                    assert e >> (w*max(1,r)) == 0 and h == h[::-1]
                    table[c,s,q] = gamma(h)
                else:
                    a=y=0
                raw.append((a,y))
                row.append((u+a,v+y))
                full.append((u+us+a,v+vs+y))
            rows.append(row)
            plane.append(full)
        folded.append(plane)
    return table

T = make_table()
def one(m,s,q): return T[core(m,s,q)]
def pencil(m,b):
    t = sum(b)
    g = one(m,0,t)
    return tuple(v + sum(one(m,s,t-s)[j]-v for s in b) for j,v in enumerate(g))

assert pencil(9,(3,3)) == (44,130071,11838584,163485656,463557326,215073354)
assert pencil(3,(6,6)) == (200,583259,50703878,674030860,1850398652,834597989)
print("table built, seconds:",round(monotonic()-start,1),flush=True)

# Exact homogeneous Horner evaluation at a dyadic point.
def eval2(g,t):
    a = t.numerator
    k = t.denominator.bit_length()-1
    assert t.denominator == 1 << k
    v = g[-1]
    shift = 0
    for b in g[-2::-1]:
        shift += k
        v = v*a+(b << shift)
    return v

def isolate(g,n,bits=36):
    # Positive dyadic brackets for |z|. Distinct sign changes exhaust degree;
    # if this grid misses any root, the assertion fails rather than certifying.
    d = len(g)-1
    out = []
    prev,pv = Fraction(0),g[0]
    for e in range(-n-6,2*n.bit_length()+4):
        unit = Fraction(2)**(e-5)
        for j in range(32,64):
            t = j*unit
            v = eval2(g,-t)
            if v == 0:
                out.append((t,t))
            elif pv*v < 0:
                l,h,lv = prev,t,pv
                for _ in range(bits):
                    mid = (l+h)/2
                    mv = eval2(g,-mid)
                    if mv == 0:
                        l=h=mid
                        break
                    if mv*lv > 0:
                        l,lv = mid,mv
                    else:
                        h = mid
                out.append((l,h))
            prev,pv = t,v
    assert len(out) == d and all(l > 0 for l,h in out)
    return out

cases = ([(k,(2*k,2*k)) for k in range(3,10)]
         + [(k,(6,6)) for k in (6,12,24,36)]
         + [(3,(k,k)) for k in (9,12,18,22)]
         + [(k,(k,k,k)) for k in (5,8,12)])
print("extensions: m, branches, n, degree G, exact outward gap bounds scaled by 10^8")
for m,b in cases:
    n = m+sum(b)
    g = pencil(m,b)
    I = isolate(g,n)
    lo = min(c/h for (l,h),(c,d) in zip(I,I[1:]))
    hi = min(d/l for (l,h),(c,d) in zip(I,I[1:]))
    print(m,b,n,len(I),lo*10**8//1,-((-hi*10**8)//1),flush=True)

pn = [1]+[0]*N
for s in range(1,N+1):
    for k in range(s,N+1):
        pn[k] += pn[k-s]

# Minimize linear sums of branch corrections over partitions, disallowing (t,).
def minimum(n,ev):
    best = None
    for t in range(2,n):
        m = n-t
        base = ev(one(m,0,t))
        cost = [0]+[ev(one(m,s,t-s))-base for s in range(1,t)]
        dp = [0]
        for k in range(1,t+1):
            dp.append(min(dp[k-i]+cost[i] for i in range(1,min(k,t-1)+1)))
        val = base+dp[-1]
        best = val if best is None else min(best,val)
    return best

A = (1,)
total = 0
for n in range(6,N+1):
    D = n-4
    A = tuple((i+1)*(A[i] if i<len(A) else 0)
              +(D-i)*(A[i-1] if i else 0) for i in range(D))
    if n < 37: continue
    euler = isolate(gamma(A),n,24)
    seps = [Fraction(0)]+[-(l+h)/2 for l,h in euler[:D//2-1]]
    margins = [minimum(n,lambda g: g[-1])]
    for i,t in enumerate(seps):
        margins.append(minimum(n,lambda g: (-1)**i*eval2(g,t)))
    count = sum(pn[t]-1 for t in range(2,n))
    if min(margins) > 0:
        total += count
    print("n, cases, all signs strict, elapsed:", n,count,
          min(margins)>0,round(monotonic()-start,1),flush=True)
print("certified parameter choices for n=37..48:",total)
```
