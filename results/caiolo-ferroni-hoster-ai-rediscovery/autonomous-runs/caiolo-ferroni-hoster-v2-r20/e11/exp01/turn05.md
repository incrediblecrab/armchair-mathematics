```python
from functools import cache
from fractions import Fraction
from itertools import accumulate
from math import comb, factorial
from time import monotonic

N = 64
start = monotonic()
C = [tuple(comb(i,j) for j in range(i+1)) for i in range(N+1)]
width = (factorial(N) << N).bit_length()+1
mask = (1 << width)-1

def gamma(h):
    D = len(h)-1
    g = []
    for k in range(D//2+1):
        g.append(h[k]-sum(v*C[D-2*i][k-i] for i,v in enumerate(g)))
    return tuple(g)

def rank(c,s,q):
    return min(3 if q >= 2 or (q and s) else 2, int(c > 0)+s+q)

@cache
def core(c,s,q):
    k = rank(c,s,q)
    if c and rank(c-1,s,q)<k: return core(c-1,s,q)
    if s and rank(c,s-1,q)<k: return core(c,s-1,q)
    if q and rank(c,s,q-1)<k: return core(c,s,q-1)
    return c,s,q

def build():
    table, planes = {}, []
    for c in range(N+1):
        rows, plane = [], []
        for s in range(N-c+1):
            raw,row,full = [],[],[]
            for q in range(N-c-s+1):
                u=v=us=vs=0
                for (a,y),z in zip(raw,C[q]):
                    u += z*a
                    v += z*y
                for prev,z in zip(rows,C[s]):
                    a,y = prev[q]
                    us += z*a
                    vs += z*y
                if core(c,s,q)==(c,s,q):
                    a0,y0 = u+us,v+vs
                    for prev,z in zip(planes,C[c]):
                        a,y = prev[s][q]
                        a0 += z*a
                        y0 += z*y
                    r = c+s+q-rank(c,s,q)
                    shift = width*(N-r)
                    a,rem = divmod((mask << (width*r))+a0-((y0 >> shift) << width),mask)
                    assert rem==0
                    y = a << shift
                    e = (-1)**r*a
                    h = tuple((e >> (width*i)) & mask for i in range(max(1,r)))
                    assert e >> (width*max(1,r))==0 and h==h[::-1]
                    table[c,s,q] = gamma(h)
                else:
                    a=y=0
                raw.append((a,y))
                row.append((u+a,v+y))
                full.append((u+us+a,v+vs+y))
            rows.append(row)
            plane.append(full)
        planes.append(plane)
    return table

T = build()
def one(m,s,q):
    return T[core(m,s,q)]

def pencil(m,b):
    t = sum(b)
    base = one(m,0,t)
    return tuple(v+sum(one(m,s,t-s)[j]-v for s in b) for j,v in enumerate(base))

# Independently verify the single-branch expansion on every 15-element pencil.
@cache
def sub(b):
    if not b: return {():1}
    out = {}
    for a,z in sub(b[:-1]).items():
        for i,k in enumerate(C[b[-1]]):
            v = tuple(sorted(a+(i,))) if i else a
            out[v] = out.get(v,0)+k*z
    return out

def rk(m,b):
    return min(3 if len(b)>=2 else 2, int(m>0)+sum(b))

@cache
def strip(m,b):
    r = rk(m,b)
    if m and rk(m-1,b)<r: return strip(m-1,b)
    for i,k in enumerate(b):
        if i and b[i-1]==k: continue
        a = b[:i]+((k-1,) if k>1 else ())+b[i+1:]
        if rk(m,a)<r: return strip(m,a)
    return m,b

@cache
def direct(m,b):
    t = m,b
    if strip(*t)!=t: return direct(*strip(*t))
    r = m+sum(b)-rk(*t)
    if r==0: return (1,)
    diff = [0]*(r+2)
    for a,z in sub(b).items():
        for c,k in enumerate(C[m]):
            if (c,a)==t or strip(c,a)!=(c,a): continue
            d = r-(c+sum(a)-rk(c,a))
            assert d>0
            scale = (-1)**(d+1)*z*k
            for i,h in enumerate(direct(c,a)):
                diff[i] += scale*h
                diff[i+d+1] -= scale*h
    h = list(accumulate(diff))[:r+1]
    assert h.pop()==-(-1)**r and h==h[::-1]
    return tuple(h)

def partitions(n,low=1):
    if n==0:
        yield ()
    for i in range(low,n+1):
        for b in partitions(n-i,i):
            yield (i,)+b

matched = 0
for m in range(1,14):
    for b in partitions(15-m):
        if len(b)>=2:
            assert pencil(m,b)==gamma(direct(m,b))
            matched += 1
assert matched==493
print("independently matched all 493 at n=15; precomputation seconds:",
      round(monotonic()-start,1),flush=True)

def val(g,t):
    a = t.numerator
    k = t.denominator.bit_length()-1
    assert t.denominator==1<<k
    v = g[-1]
    for j,b in enumerate(g[-2::-1],1):
        v = v*a+(b<<(k*j))
    return v

def isolate(g,n,bits=30):
    roots = []
    old,ov = Fraction(0),g[0]
    for e in range(-n-6,2*n.bit_length()+4):
        unit = Fraction(2)**(e-5)
        for j in range(32,64):
            t = j*unit
            v = val(g,-t)
            if v==0:
                roots.append((t,t))
            elif ov*v<0:
                l,h,lv = old,t,ov
                for _ in range(bits):
                    mid = (h+l)/2
                    mv = val(g,-mid)
                    if mv==0:
                        l=h=mid
                        break
                    if mv*lv>0: l,lv = mid,mv
                    else: h=mid
                roots.append((l,h))
            old,ov = t,v
    assert len(roots)==len(g)-1 and all(l>0 for l,h in roots)
    return roots

def minimum(n,ev):
    best = None
    for t in range(2,n):
        m = n-t
        base = ev(one(m,0,t))
        cost = [0]+[ev(one(m,s,t-s))-base for s in range(1,t)]
        dp = [0]
        for j in range(1,t+1):
            dp.append(min(dp[j-i]+cost[i] for i in range(1,min(j,t-1)+1)))
        v = base+dp[-1]
        best = v if best is None else min(best,v)
    return best

pn = [1]+[0]*N
for s in range(1,N+1):
    for j in range(s,N+1): pn[j]+=pn[j-s]
A = (1,)
total = zeros = 0
bad = []
for n in range(6,N+1):
    D = n-4
    A = tuple((i+1)*(A[i] if i<len(A) else 0)
              +(D-i)*(A[i-1] if i else 0) for i in range(D))
    I = isolate(gamma(A),n,24)
    seps = [Fraction(0)]+[-(l+h)/2 for l,h in I[:D//2-1]]
    assert len(seps)==D//2
    leading = minimum(n,lambda g:g[-1])
    margins = [minimum(n,lambda g:(-1)**i*val(g,t)) for i,t in enumerate(seps)]
    if min([leading]+margins)<=0:
        bad.append((n,leading,[i for i,v in enumerate(margins) if v<=0]))
    else:
        count = sum(pn[t]-1 for t in range(2,n))
        total += count
        zeros += count*D
    if n in (15,36,48,56,64):
        print("n, cases at n, cumulative certified cases, cumulative negative H roots, failures:",
              n,sum(pn[t]-1 for t in range(2,n)),total,zeros,bad,flush=True)
print("uncertified sizes:",bad)
for m,b in [(12,(24,24)),(12,(26,26)),(52,(6,6)),(3,(30,31)),(16,(16,16,16))]:
    n=m+sum(b)
    I=isolate(pencil(m,b),n,36)
    lo=min(c/h for (l,h),(c,d) in zip(I,I[1:]))
    hi=min(d/l for (l,h),(c,d) in zip(I,I[1:]))
    print("m, branches, n, degree G, gap bounds times 1e8:",
          m,b,n,len(I),lo*10**8//1,-((-hi*10**8)//1))
```
