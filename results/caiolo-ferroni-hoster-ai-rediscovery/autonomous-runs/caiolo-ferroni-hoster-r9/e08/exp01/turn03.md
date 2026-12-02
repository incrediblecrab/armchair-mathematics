```python
from math import comb
from fractions import Fraction

# Test whether the relaxation direction strictly interlaces the entire pencil.
# Delta is gamma(A_r): for a Boolean lattice the difference between flags
# with and without the final internal rank is exactly the relaxation increment.
R = 100

def gamma(h):
    n = len(h)-1
    assert h == h[::-1]
    g = []
    for i in range(n//2+1):
        g.append(h[i]-sum(c*comb(n-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

def mul(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        if c:
            for j,f in enumerate(b):
                v[i+j] += c*f
    return v

A, F = [[1]], [[1]]
for n in range(1,R+1):
    a = [0]*n
    for j,c in enumerate(A[-1]):
        a[j] += (j+1)*c
        if j+1<n:
            a[j+1] += (n-j-1)*c
    A.append(a)
    f = [1]+[0]*n
    for j in range(1,n+1):
        c = comb(n,j)
        for i,v in enumerate(A[j]):
            f[1+i] += c*v
    F.append(f)

# D_d = Z_d-Q_d = (-1)^(d+1) [d]_x.
def add_D(out,a,d,c):
    c *= (-1)**(d+1)
    acc = 0
    for j in range(len(out)):
        if j < len(a):
            acc += a[j]
        if 0 <= j-d < len(a):
            acc -= a[j-d]
        out[j] += c*acc

# Binomial convolution removes the recursion over unions of full legs.
# V=-Q'/Q for Q(z)=sum Q_d z^d/d!: Q'=-Q-xZ and Z/Q enumerates A_n.
V = [[1,1]]+[[0]+a for a in A[1:]]
T, correction = [None], [None]
for n in range(1,R+1):
    v = [(-1)**(n+1)]*n
    w = [0]*(n-1)
    for i in range(n-1):
        c = comb(n,i)
        add_D(v,V[i],n-1-i,c)
        add_D(w,F[i],n-1-i,c)
    T.append(v)
    correction.append([a+b for a,b in zip(w+[0],[0]+w)])

def generators(r):
    # G_fully_relaxed = sum_j e_j(s) gamma(F_j*T_{r-j})
    # minus the spurious contribution from the nonexistent zero-leg tip flat.
    basis = []
    for j in range(r):
        h = mul(F[j],T[r-j])
        if j == 0:
            h = [a-b for a,b in zip(h,correction[r])]
        basis.append(gamma(h))
    gs = []
    for m in range(r):
        # Coefficient of each degree-m square-free monomial in u_i=s_i-2.
        ws = [comb(r-m,j-m) << (j-m) for j in range(m,r)]
        gs.append(tuple(sum(c*v for c,v in zip(ws,col))
                        for col in zip(*basis[m:])))
    return gs

def at(g,z):
    p,q = z.numerator,z.denominator
    v,scale = g[-1],1
    for c in g[-2::-1]:
        scale *= q
        v = c*scale-p*v
    return v

def isolate(D):
    d = len(D)-1
    lo = D[0].bit_length()-D[1].bit_length()-2
    hi = D[-2].bit_length()-D[-1].bit_length()+3
    for N in (4,8,16,32,64,128):
        roots = []
        last,val = Fraction(0),D[0]
        for j in range(lo,hi+1):
            step = Fraction(1 << max(j,0),N << max(-j,0))
            for i in range(N,2*N):
                z = i*step
                v = at(D,z)
                if v == 0:
                    roots.append((z,z))
                elif val*v < 0:
                    roots.append((last,z))
                last,val = z,v
        if len(roots) == d:
            return roots
    raise ArithmeticError(("grid failed",d,len(roots)))

def certify(r):
    D = gamma(A[r])
    gs = generators(r)
    if r == 7:
        assert D == (1,114,720,272)
        # Three legs of size 3, four of size 2.
        actual = tuple(sum(comb(3,m)*gs[m][i] for m in range(4))-144*c
                       for i,c in enumerate(D))
        assert actual == (1146,61578,229330,53808)
    Bmin = []
    for i in (0,-1):
        Bmin.append(min(r*g[i]-2**(r-1-m)*(r-m)*D[i] for m,g in enumerate(gs)))
    assert min(Bmin)>0, (r,Bmin)
    brackets = []
    for j,(l,h) in enumerate(isolate(D)):
        s = (-1)**j
        for refinements in range(65):
            bad = next((m for m,g in enumerate(gs)
                        if s*at(g,l)<=0 or s*at(g,h)<=0),None)
            if bad is None:
                brackets.append((l,h))
                break
            mid = (l+h)/2
            y = s*at(D,mid)
            if y>0:
                l = mid
            elif y<0:
                h = mid
            else:
                l = h = mid
        else:
            return False,(j,bad,str(l),str(h),gs[bad])
    # Each generator has a root between successive brackets and beyond the
    # last: none remains inside a bracket. Its value at each Delta root has
    # the sign of Delta', so all residues of G_fully_relaxed/Delta are positive.
    assert all(g[-1]>0 for g in gs)
    return True,(Bmin,[(str(l),str(h)) for l,h in brackets])

count = 0
for r in range(7,R+1):
    ok,cert = certify(r)
    if not ok:
        print("INTERLACING NOT CERTIFIED",r,cert,flush=True)
        break
    count += r
    if r in (7,20,40,60,80,100):
        print("rank",r,"cumulative generators",count,
              "min scaled endpoint constant and leading coefficients",cert[0],
              "first/last positive brackets for -Delta roots",cert[1][0],cert[1][-1],
              flush=True)
else:
    print("STRICT POSITIVE RESIDUES throughout ranks 7..",R,
          "; generators =",count,flush=True)
```
