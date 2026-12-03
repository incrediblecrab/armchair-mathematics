```python
from math import factorial, prod
from fractions import Fraction
from collections import defaultdict

# A cut-switch for ordinary Hall valid at every fixed width k for all
# sufficiently large d. Work with transposed shapes of lengths k and k+1.
# For a source alpha, shrink each row by k/(k+1) and insert a new row
# containing the remaining cells. For a target beta, drop its largest
# row and redistribute those cells equally among the remaining k rows.
# The resulting T(alpha), S(beta) are always cross-neighbors.
def T(a):
    k = len(a)
    z = [max(1,k*x//(k+1)) for x in a]
    extra = sum(a)-sum(z)
    assert extra >= 1
    return tuple(sorted(z+[extra],reverse=True))

def S(b):
    k = len(b)-1
    q,r = divmod(b[0],k)
    return tuple(x+q+(i<r) for i,x in enumerate(b[1:]))

def parts(n,k,cap=None):
    if cap is None: cap=n
    if k==1:
        if 1<=n<=cap: yield (n,)
    else:
        for x in range(min(cap,n-k+1),(n+k-1)//k-1,-1):
            for t in parts(n-x,k-1,x):
                yield (x,)+t

def exact_switch(d,k):
    fac=[factorial(i) for i in range(d+k+2)]
    def f2(t):
        z=[x+len(t)-1-i for i,x in enumerate(t)]
        f,r=divmod(fac[d]*prod(v-w for i,v in enumerate(z) for w in z[i+1:]),
                   prod(fac[v] for v in z))
        assert not r
        return f*f

    # Aggregate incoming squared dimensions and the coordinate extrema
    # needed to detect a nonedge between any two preimages.
    A,B={},{}
    for a in parts(d,k):
        t=T(a)
        assert all(x>=y for x,y in zip(a,t[1:]))
        w=f2(a)
        if t not in A: A[t]=[0,list(a)]
        A[t][0]+=w
        for i in range(k):
            A[t][1][i]=min(A[t][1][i],a[i])
    for b in parts(d,k+1):
        s=S(b)
        assert all(x>=y for x,y in zip(s,b[1:]))
        w=f2(b)
        if s not in B: B[s]=[0,list(b[1:])]
        B[s][0]+=w
        for i in range(k):
            B[s][1][i]=max(B[s][1][i],b[i+1])

    # For every possible coordinate witnessing a nonedge, minimize the
    # ratio [f(Ta)^2 / mass(T^-1(Ta))] [f(Sb)^2 / mass(S^-1(Sb))].
    # Ratio >=1 lets us pay for all bad preimages of (Sb,Ta) at once.
    def smaller(x,y):
        return x if y is None or x[0]*y[1]<x[1]*y[0] else y
    la=[[None]*(d+1) for _ in range(k)]
    rb=[[None]*(d+1) for _ in range(k)]
    for group,tab in ((A,la),(B,rb)):
        for t,(w,ext) in group.items():
            ratio=(f2(t),w)
            for i,v in enumerate(ext):
                tab[i][v]=smaller(ratio,tab[i][v])
    best=None
    for i in range(k):
        left=None
        for x in range(1,d+1):
            r=rb[i][x]
            if left and r:
                best=smaller((left[0]*r[0],left[1]*r[1]),best)
            l=la[i][x]
            if l: left=smaller(l,left)
    if best is None: return "no nonedges"
    n,z=best
    # Return exact floor(log2(minimum ratio)), without floating point.
    e=n.bit_length()-z.bit_length()
    if (n < z<<e) if e>=0 else (n<<(-e) < z): e-=1
    return ("certified" if n>=z else "switch inconclusive",e)

for k,ds in ((2,(12,36,72,144,300,600,1200)),
             (3,(16,40,80,132,200,300)),
             (4,(20,40,65,90)), (5,(30,50))):
    print("width",k,"(d,exact switch status and floor log2 gain):",
          [(d,exact_switch(d,k)) for d in ds],flush=True)

# Uniform proof of eventual success, independently of the finite tests.
# For normalized row lengths x,y let D_r(x)=log(r)-H(x). Ignoring
# rounding, T(x) has D_{k+1}=k*D_k(x)/(k+1). Writing p=y_1,
# S(y)=(1-p)*normalized_tail+p*uniform_k; convexity of KL gives
# D_{k+1}(y)-D_k(S(y)) >= binary_KL(p || 1/(k+1)).
# If y_{i+1}>x_i then (1/k-x_i)_+ + p-1/(k+1) >= 1/[k(k+1)].
# Binary Pinsker and weighted Cauchy give combined entropy gain at least
# gamma = 2/[(k+2) k^2 (k+1)^2] on every bad pair.
#
# Rounding either map costs at most k*log(2d) in d*H: the transferred
# mass is <=k and every intermediate coordinate in cell units is >=1/2.
# The hook and multinomial type bounds give
# e^(dH)/(2d)^(r*(r-1)/2+r) <= f^shape <= e^(dH).
# Thus f(Sb)f(Ta)/(f(a)f(b)) >= exp(gamma*d)/(2d)^(k*k+4*k+1).
# At most (d+1)^(2*k-1) input pairs have any specified image.
# With L=k*k+5*k+1, gamma*d >= L*log(2d) suffices for squared masses.
# For a source cut X, all X times complement(N(X)) go into complement(X)
# times N(X). The product-mass comparison is exactly normalized Hall.
def cutoff(k):
    L=k*k+5*k+1
    B=L*(k+2)*k*k*(k+1)**2//2
    t=1
    while 2**t<2*B*t: t+=1
    d=B*t
    assert 2**t>=2*d and d>B
    # d/B-log(2d) is increasing thereafter.
    return d,t
print("all-size-tail ordinary Hall certificate (k, first sufficient d, exponent):",
      [(k,*cutoff(k)) for k in (2,3,4,5,8,16,32,64,100)])
```
