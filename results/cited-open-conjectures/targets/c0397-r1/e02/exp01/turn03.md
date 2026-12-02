```python
from math import comb, factorial
from fractions import Fraction
from time import monotonic

# Seek a sign proof without needing the missing cross-interlacer.
# a=f_{i+1}, f=f_i, g=f_{i-1}; H_i=g+U_m f, H_{i+1}=f+U_{m-1}a.
# At a zero of H_i, the desired sign is H_{i+1}f>0. Identically,
# H_{i+1}f-H_i a = (f^2-ga) + x[(1-x)(a'f-af')-af].
# The second term is positive for x<0 by the positive residues of a/f.
# Test whether the first term, or failing that the full expression, is
# strictly positive on the ENTIRE negative axis, not just at sampled points.

def add(p,q,sgn=1):
    r = p[:] + [0]*max(0,len(q)-len(p))
    for j,c in enumerate(q): r[j] += sgn*c
    while r and not r[-1]: r.pop()
    return r

def mul(p,q):
    r = [0]*(len(p)+len(q)-1)
    for i,c in enumerate(p):
        for j,b in enumerate(q): r[i+j] += c*b
    return r

def U(m,p):
    r = [0]*(len(p)+1)
    for j,c in enumerate(p):
        r[j] += (j+1)*c
        r[j+1] += (m-j)*c
    return r

def axis_certificate(p):
    # x=-t/(1-t). Bernstein controls of (1-t)^d P(-t/(1-t)),
    # scaled by d!. Positive controls prove positivity throughout a leaf.
    d = len(p)-1
    B = [(-1)**j*c*factorial(j)*factorial(d-j) for j,c in enumerate(p)]
    stack = [(B,0,0)]
    leaves = deepest = 0
    while stack:
        b,n,h = stack.pop()
        if min(b)>=0 and b[0]>0 and b[-1]>0:
            leaves += 1
            deepest = max(deepest,h)
            continue
        if b[0]<=0 and n>0:
            return False, str(Fraction(-n,2**h-n)), leaves, deepest
        if b[-1]<=0 and n+1<2**h:
            return False, str(Fraction(-n-1,2**h-n-1)), leaves, deepest
        if h>=200: raise ArithmeticError(("unresolved interval",n,h))
        left,right = [b[0]<<d],[b[-1]<<d]
        for j in range(1,d+1):
            b = [v+w for v,w in zip(b,b[1:])]
            left.append(b[0]<<(d-j))
            right.append(b[-1]<<(d-j))
        mid = Fraction(2*n+1,2**(h+1))
        if left[-1]<=0:
            return False,str(-mid/(1-mid)),leaves,deepest
        # Primitive rescaling keeps repeated bisection inexpensive.
        for child,idx in ((right[::-1],2*n+1),(left,2*n)):
            shift = min((v & -v).bit_length()-1 for v in child if v)
            stack.append(([v>>shift for v in child],idx,h+1))
    return True,None,leaves,deepest

def exact_eval(p,t):
    t = Fraction(t)
    v = 0
    for c in p[::-1]: v = v*t+c
    return v

start = monotonic()
row = [[1,1],[1]]
tested = failures = fullfail = leaves = depth = 0
for r in range(2,65):
    old,row = row,[]
    for i in range(r+1):
        m = 3*(r-1)-i
        row.append(U(m+1,add(old[i-1] if i else [],
                             U(m,old[i]) if i<r else [])))
    indices = range(1,r) if r<=32 else range(r//2-2,r//2+3)
    for i in indices:
        a,f,g = row[i+1],row[i],row[i-1]
        m = 3*r-i
        T = add(mul(f,f),mul(g,a),-1)
        assert T[0] == comb(r,i)**2-comb(r,i-1)*comb(r,i+1)
        ok,w,L,D = axis_certificate(T)
        tested += 1
        leaves += L
        depth = max(depth,D)
        if not ok:
            failures += 1
            assert exact_eval(T,w)<=0
            W = add(mul(add(f,U(m-1,a)),f),mul(add(g,U(m,f)),a),-1)
            wok,ww,_,_ = axis_certificate(W)
            if not wok:
                assert exact_eval(W,ww)<=0
                fullfail += 1
            if failures<=3 or (not wok and fullfail<=3):
                print("row,center,T witness,W witness:",r,i,w,ww,flush=True)
    if r in (16,32,48,64):
        print("through",r,"tested",tested,"T failures",failures,
              "full sign failures",fullfail,"T positive leaves",leaves,
              "max depth",depth,"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>225: break
```
