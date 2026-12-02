```python
from math import comb, factorial
from importlib.util import find_spec

# t=x^2. Coefficients in capital arrays are multiplied by (s!)^2.
# T_r is the trace of the tail kernel on sites >= r+1.
def T(r, s):
    if s <= r:
        return 0
    return (-1)**(s-r-1) * comb(2*s-2, s-r-1)

def Jsq(r, s):
    if s < r:
        return 0
    return (-1)**(s-r) * comb(2*s, s-r)

def prod(A, B, s):
    return sum(comb(s,h)**2*A(h)*B(s-h) for h in range(s+1))

def shapes(n, cap):
    if n == 0:
        yield ()
    for h in range(min(n,cap),0,-1):
        for p in shapes(n-h,h):
            yield (h,)+p

# Check an efficient aggregate two-site computation against actual RSK shapes.
# V_r=Tr(K)-Tr(K^2) on this same tail. Reflection makes V even in r.
N=14
V=[[0]*(N+2) for _ in range(N+1)]
for s in range(N):
    for r in range(N+1):
        V[s+1][r]=(V[s][abs(r-1)]-2*V[s][r]+V[s][r+1]
                   +prod(lambda h:Jsq(r,h),lambda h:Jsq(r,h),s))
for n in range(1,N+1):
    tailpairs=[0]*(n+1)
    for p in shapes(n,n):
        hooks=1
        for a,row in enumerate(p):
            for b in range(row):
                hooks*=row-b+sum(v>b for v in p[a+1:])
        f=factorial(n)//hooks
        for r in range(n+1):
            occ=sum(v-a>=r+1 for a,v in enumerate(p))
            tailpairs[r]+=comb(occ,2)*f*f
    for r in range(n+1):
        twice=sum(comb(n,s)**2*factorial(n-s)*
                  (prod(lambda h:T(r,h),lambda h:T(r,h),s)-T(r,s)+V[s][r])
                  for s in range(n+1))
        assert twice==2*tailpairs[r], (n,r,twice,tailpairs[r])
print("Aggregate two-site identity agrees with hook counts through n =",N)
print("Optional exact backends:", {m:bool(find_spec(m)) for m in ("flint","gmpy2","numba")})

n,k=1296,91
R=(n-1).bit_length()
w=[factorial(n)]
for s in range(n):
    w.append(w[-1]*(n-s)//(s+1)**2)
assert w[-1]==1
def one(i):
    # K_ii = T_{i-1}-T_i; directly extract e^t K_ii
    b=1
    ans=0
    for h in range(i,n+1):
        ans+=(-1 if (h-i)%2 else 1)*w[h]*b
        if h<n:
            b=b*(2*h)*(2*h+1)//((h+1-i)*(h+i))
    return ans
A=[one(i) for i in range(k-R,k+R+1)]
assert all(x>0 for x in A)
den=A[R]**2
print("starting stencil",k-R,k+R,"one-site central ratio floor(10^12 q)",
      10**12*A[R-1]*A[R+1]//den, "(occupation counts, not yet LIS counts)")
```
