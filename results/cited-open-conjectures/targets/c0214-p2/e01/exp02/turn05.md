```python
from fractions import Fraction
from itertools import accumulate
from math import comb, factorial
from operator import mul, sub
from time import monotonic

BOUND = 640
start = monotonic()

def degree(h, n):
    return 4*n+3 if h == 0 else (2*n+1)*h+2

def maxn(h, bound):
    return (bound-3)//4 if h == 0 else ((bound-2)//h-1)//2

def minor(u, v):
    return sum(map(mul, accumulate(u), v)) - sum(map(mul, accumulate(v), u))

def prefix(v):
    return list(accumulate(v))

def suffix(v):
    return list(accumulate(reversed(v)))[::-1]

def K(v):
    return prefix(reversed(list(accumulate(reversed(v)))))

def paired(ns):
    out = {(h,n): [] for h in (0,2) for n in ns}
    for t in range(2*ns[-1]+4):
        u, v = [1]*(t+1), list(range(t+1))
        w = K(u)
        for n in range(1,ns[-1]+1):
            u,v = w,K(v)
            w = K(u)
            if n >= ns[0] and t <= 2*n+3:
                out[0,n].append(minor(u,v))
                out[2,n].append(minor(u,w))
    return out

def top(h,n):
    # A row of length 2h forces P(-1),...,P(-(2h-1)) to vanish by reciprocity.
    return degree(h,n)-2*h+2

def ordinary_transfer(h,ns):
    out = {(h,n): [] for n in ns}
    for t in range(top(h,ns[-1])+1):
        u = [comb(t+h-1-p,h) for p in range(t+1)]
        v = [1]*(t+1)
        for n in range(1,ns[-1]+1):
            for _ in range(h-1):
                u,v = suffix(u),suffix(v)
            u,v = prefix(u),prefix(v)
            if n>=ns[0] and t<=top(h,n):
                out[h,n].append(minor(u,v))
    return out

def compressed(h,ns):
    # D_j(x)=binom(x+j(h-1),jh); T D_j(x)=D_{j+1}(t+1)-D_{j+1}(x).
    J = ns[-1]+2
    D, S = [1]+[0]*(J-1), [0]*J
    M = [[0]*k for k in range(J)]
    out = {(h,n): [] for n in ns}
    for t in range(top(h,ns[-1])+1):
        for k in range(1,min(t+1,J)):
            row, sk, dk = M[k], S[k], D[k]
            for j in range(k):
                row[j] += D[j]*sk-dk*S[j]
        S = [s+d for s,d in zip(S,D)]
        x = t+1
        D = [1]+[0 if x<j else 1 if x==j else D[j]*(x+j*(h-1))//(x-j)
                  for j in range(1,J)]
        weights = [D[j] if j%2 else -D[j] for j in range(1,J)]
        a = [1]
        for r in range(1,J):
            a.append(sum(map(mul,reversed(a),weights)))
        for n in ns:
            if t > top(h,n):
                continue
            u = [(-1)**j*a[n-j] for j in range(n+1)]+[0]
            v = [(-1)**j*a[n+1-j] for j in range(n+2)]
            out[h,n].append(sum(
                v[k]*sum(map(mul,u,M[k]))-u[k]*sum(map(mul,v,M[k]))
                for k in range(1,n+2)))
    return out

def interpolate(h,n,values):
    N = degree(h,n)
    if h in (0,2):
        left = -len(values)-2
        f = [(-1)**N*y for y in reversed(values)] + [0,0] + values
    else:
        left = 1-2*h
        f = [0]*(2*h-1) + values
    assert len(f) >= N+2 and values[:2] == [0,1]
    d = []
    for _ in range(N+1):
        d.append(f[0])
        f = list(map(sub,f[1:],f))
    assert f and not any(f)
    c, den = [d[-1]], 1
    for k in range(N-1,-1,-1):
        den *= k+1
        b = left+k
        c = [d[k]*den-b*c[0]] + [x-b*y for x,y in zip(c,c[1:])] + [c[-1]]
    assert c[0] == 0 and c[-1]>0 and sum(c)==den==factorial(N)
    return c,den

prior = {(h,n) for h in [0]+list(range(2,133))
         for n in range(1,maxn(h,400)+1)}
prior.update((h,n) for h in (0,2) for n in range(100,351,25))
for h,ns in [(1000,[1]),(512,[1,2]),(256,[1,2,3]),(128,[2,3,4,6,8]),
             (64,[3,4,8,12,16]),(32,[8,12,16,24,32]),(16,[16,24,32,40]),
             (8,[32,48,64]),(4,[64,96,128])]:
    prior.update((h,n) for n in ns)
assert (len(prior),sum(degree(*key) for key in prior)) == (915,250237)
done = set(prior)
checked = zeros = negatives = 0

def check(vals):
    global checked, zeros, negatives
    for (h,n),v in vals.items():
        c,den = interpolate(h,n,v)
        if h==2:
            assert c[1]*((2*n+3)*comb(2*n+2,n+1)) == den
        zeros += c[1:].count(0)
        bad = [j for j,y in enumerate(c) if y<0]
        if bad:
            print("NEGATIVE h,n,N,j,coefficient:",
                  h,n,len(c)-1,bad[0],Fraction(c[bad[0]],den),flush=True)
        negatives += len(bad)
        done.add((h,n))
        checked += 1

assert maxn(0,BOUND)==maxn(2,BOUND)
check(paired(list(range(100,maxn(0,BOUND)+1))))
last = 2
for h in range(3,(BOUND-2)//3+1):
    ns = list(range(max(1,maxn(h,400)+1),maxn(h,BOUND)+1))
    if ns:
        check(ordinary_transfer(h,ns) if h<11 else compressed(h,ns))
    last = h
    if h in (3,6,10,20,50,100,212) or monotonic()-start>240:
        print("h, checked this run, new zero/negative terms, elapsed:",
              h,checked,zeros,negatives,round(monotonic()-start,1),flush=True)
    if monotonic()-start>240:
        break

all640 = {(h,n) for h in [0]+list(range(2,(BOUND-2)//3+1))
          for n in range(1,maxn(h,BOUND)+1)}
missing = all640-done
complete = min((degree(*key) for key in missing),default=BOUND+1)-1
print("complete cell bound, first unfinished h (if any):",
      complete,last+1 if missing else None)
print("within complete bound: shapes, positive-degree terms:",
      sum(degree(*k)<=complete for k in done),
      sum(degree(*k) for k in done if degree(*k)<=complete))
print("union of all runs: distinct shapes, positive-degree terms, zeros, negatives:",
      len(done),sum(degree(*key) for key in done),zeros,negatives)
```
