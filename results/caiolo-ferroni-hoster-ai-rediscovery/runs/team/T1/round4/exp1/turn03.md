```python
from math import comb
from fractions import Fraction as Q
from time import monotonic

# Direct coefficient extraction, not interpolation. K_n=(-1)^n(1+...+x^n).
# In exponential generating functions in the leg count, T*K=-B(pt)*K'
# for the augmented polynomials T of tip-containing independent-leg flats.
# Thus H_full=B(pt)*M, M=integral(K)+(-K'/K)*integral(integral(K)).
# Since -K'/K=1+x*A(t), M_n=A_n-(1+x)*D_n/x for n>=1, where
# D_n=[t^n/n!] exp(-t)*A(t) is the excedance derangement polynomial.
R = 90
A, B, D = [[1]], [[1]], [[1]]
def gamma(v):
    v = v[:]
    n = len(v)-1
    g = []
    for k in range(n//2+1):
        a = v[k]
        g.append(a)
        for j in range(n-2*k+1):
            v[k+j] -= a*comb(n-2*k,j)
    assert not any(v)
    return g

BG, MG = [[1]], [None]
for n in range(1,R+1):
    prev = A[-1]
    a = [(k+1)*(prev[k] if k<len(prev) else 0)
         + (n-k)*(prev[k-1] if k else 0) for k in range(n)]
    A.append(a)
    de = [0]*(n+1)
    f = [1]+[0]*n
    for i in range(n+1):
        c = comb(n,i)
        for j,v in enumerate(A[i]):
            de[j] += (-1)**(n-i)*c*v
            if i:
                f[j+1] += c*v
    assert de[0]==0
    BG.append(gamma(f))
    MG.append(gamma([a[j]-de[j+1]-de[j] for j in range(n)]))

def rows(r,shift):
    eg = gamma(A[r])
    ans = [[0]*len(eg) for _ in range(r)]
    for i in range(r):
        part = [0]*len(eg)
        c = comb(r,i)
        for j,a in enumerate(BG[i]):
            for h,b in enumerate(MG[r-i]):
                part[j+h] += c*a*b
        if i==r-1:
            part = [a-b for a,b in zip(part,eg)]
        for k in range(i+1):
            v = comb(i,k)*shift**(i-k)
            for j,a in enumerate(part):
                ans[k][j] += v*a
    assert all(f[0]==(r-1)*comb(r-1,k)*shift**(r-1-k)
               and f[-1]>0 for k,f in enumerate(ans))
    return ans,eg

def ev(f,t):
    # All queried rationals are dyadic.
    n = t.numerator
    bits = t.denominator.bit_length()-1
    v = f[-1]
    b = 0
    for i in range(len(f)-2,-1,-1):
        b += bits
        v = n*v + (f[i]<<b)
    return v

def brackets(r,eg):
    d = len(eg)-1
    for lev in range(9):
        m = 1<<lev
        out, last, sign = [], Q(0), 1
        for e in range(-r-3, 2*r.bit_length()+6):
            scale = Q(2)**e / m
            for i in range(m,2*m):
                t = -scale*i
                v = ev(eg,t)
                if v == 0:
                    continue
                s = 1 if v>0 else -1
                if s!=sign:
                    out.append((last,t))
                    if len(out)==d:
                        return out
                last,sign=t,s
    raise ArithmeticError(("could not bracket Eulerian zeros",r))

def verify(r,shift):
    rr,eg = rows(r,shift)
    out = brackets(r,eg)
    refinements = 0
    for j,(near,far) in enumerate(out):
        s = (-1)**j
        def good(t):
            return all(s*ev(f,t)>0 for f in rr)
        a,b = good(near),good(far)
        for step in range(48):
            if a and b:
                break
            mid = (near+far)/2
            v = s*ev(eg,mid)
            if not v:
                a = b = good(mid)
                break
            if v>0:
                near,a = mid,good(mid)
            else:
                far,b = mid,good(mid)
        if not (a and b):
            return False,j,near,far
        refinements = max(refinements,step)
    return True,refinements

start = monotonic()
success,weak,failed = [],[],[]
for r in range(7,R+1):
    if r==7:
        rr,eg = rows(r,1)
        assert [sum(a) for a in zip(*rr)]==[384,20612,75611,17136]
        assert eg==[1,114,720,272]
    res = verify(r,1)
    if res[0]:
        success.append(r)
    else:
        res2 = verify(r,2)
        (weak if res2[0] else failed).append(r)
        print("rank",r,"shift 1 unresolved at",res[1],"shift 2",res2[:2],flush=True)
    if r==7 or r%5==0:
        print("through",r,"p>=1 passes",len(success),"p>=2 only",weak,
              "unresolved",failed,"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235:
        break
print("certified ranks for p>=1:",success)
print("additional ranks for p>=2:",weak,"unresolved:",failed)
```
