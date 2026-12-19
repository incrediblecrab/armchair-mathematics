```python
from collections import Counter
from functools import lru_cache
from itertools import accumulate

# Test an all-r, all-k edge formula for the same six-term integer.
# This includes d=r, where the smallest relative margin occurred.
# Q=(1,q,...,q^(k-1)), H'=product_c [arm(c)+1+k*leg(c)].
# Macdonald Cauchy gives C/H'=[P_(2r,r)(Y)] s_(r^3)[Y Q] in two Y variables.
#
# For f_s=[z^(r-s)]s_(r^3)[(1+z)Q], 0<=s<=r, all f_s start at q^r.
# The matrix taking the P_(2r+j,r-j) coefficients to f_s has entries
# g(j-s)*g(r+j+s)/g(r+2*j), where g(i)=h_i(Q), by Lemma 3.6.
# For i>=r, g(i)=1/(q;q)_(k-1) mod q^(r+1), so after removing q^r the
# needed inverse row is given, to this precision, by prod_h (1-q^h*z).
#
# Apply the rectangular Weyl formula s_(r^3)(X)=sum_|I|=3
# (prod_{i in I}X_i)^r / prod_{i in I,j not in I}(1-X_j/X_i).
# Here X=(1,z,q,q*z,...). All subsets of q-weight >=2 have a
# lower-weight omitted letter, so after expanding at q=0 they start
# strictly beyond q^(2r). The two minimal subsets are (1,z,q) and
# (1,z,q*z). The second starts at q^r*z^(2r); its equal-level factor
# 1/(1-1/z)=-z/(1-z) means reaching z^r costs at least q^(r+1).
# In the first subset, prod_h(1-q^h*z) cancels denominator factors.
# The remaining z-dependent factors are (1-q^h/z)^-1(1-q^(h-1)*z)^-1
# for h=2,...,k-1. Their constant term is the Gaussian-square sum below.
# Thus C = q^r H' * G_k modulo q^(2r+1), where G_k is manifestly positive.

def mul(p, f):
    for j,h in f.items():
        assert j > 0
        if not h or j >= len(p):
            continue
        if h > 0:
            for _ in range(h):
                p[j:] = [x-y for x,y in zip(p[j:],p)]
        else:
            for _ in range(-h):
                if j == 1:
                    p = list(accumulate(p))
                else:
                    for i in range(j,len(p)):
                        p[i] += p[i-j]
    return p

def G(k, end):
    p = [1]+[0]*end
    if k >= 3:
        for m in range(1,end//3+1):
            # q^(3m) * Gaussian(k-3+m,m)^2
            f = Counter()
            for j in range(1,m+1):
                f[k-3+j] += 2
                f[j] -= 2
            t = mul([1]+[0]*(end-3*m),f)
            p[3*m:] = [a+b for a,b in zip(p[3*m:],t)]
    f = Counter({1:-1})
    for j in range(2,k):
        f[j] -= 2
        f[j-1] -= 1
    return mul(p,f)

def cell(u,i,j,k):
    a,l = u[i]-j,int(i==0 and j<=u[1])
    return a+k*(l+1),a+1+k*l

@lru_cache(None)
def strip(u,v,k):
    f = Counter()
    cols = set(range(v[0]+1,u[0]+1)) | set(range(v[1]+1,u[1]+1))
    for i in range(2):
        if u[i] == v[i]:
            continue
        for j in range(1,v[i]+1):
            if j not in cols:
                s,t = cell(v,i,j,k)
                h,g = cell(u,i,j,k)
                f.update((s,g))
                f.subtract((t,h))
    return f

def six(r,k):
    end = 2*r+1
    mu = (2*r,r)
    terms = [0]*(end+1)
    for x,y,z,sign in ((r,r,r,1),(r+1,r,r-1,-2),(r+2,r-1,r-1,1),
                       (r+1,r+1,r-2,1),(r+2,r,r-2,-1)):
        if z < 0:
            continue
        for a in range(r,2*r+1):
            b = x+y-a
            if 0 <= b <= r and b <= x <= a:
                f = strip(mu,(a,b),k).copy()
                f.update(strip((a,b),(x,0),k))
                t = mul([1]+[0]*end,f)
                terms = [v+sign*w for v,w in zip(terms,t)]
    h = Counter(cell(mu,i,j,k)[0] for i,w in enumerate(mu) for j in range(1,w+1))
    h[1] -= 3*r
    strip.cache_clear()
    return mul(terms,h)

def edge(r,k):
    h = Counter(cell((2*r,r),i,j,k)[1]
                for i,w in enumerate((2*r,r)) for j in range(1,w+1))
    h[1] -= 3*r
    return [0]*r + mul(G(k,r+1),h)

cases = ([(r,k) for r in range(1,37) for k in (2,3,4,5,6,8,12,16,24,40)]
         + [(r,k) for r in (48,64,96,128) for k in (2,3,8,32,r,r+1)])
cases = sorted(set(cases))
count = 0
for r,k in cases:
    a,b = six(r,k),edge(r,k)
    assert a[:-1] == b[:-1], (r,k,next(i for i in range(len(a)) if a[i]!=b[i]))
    assert a[r] == 1 and a[r+1] == 3*r-(k==2)
    assert min(a[r:]) > 0
    count += len(a)-1
    # Extra degree, not part of the claimed congruence: the second
    # minimal subset first contributes here, with a negative correction.
    assert a[-1]-b[-1] == (-1 if k==2 else -r-2), (r,k,a[-1]-b[-1])
    if (r,k) in ((2,2),(16,20),(32,8),(128,128)):
        print("r,k, C_r, C_(r+1), C_(2r), C_(2r+1), correction:",
              r,k,a[r],a[r+1],a[2*r],a[-1],a[-1]-b[-1],flush=True)
print("exact edge comparison: pairs, degrees through 2r, first omitted degrees:",
      len(cases),count,len(cases))
```
