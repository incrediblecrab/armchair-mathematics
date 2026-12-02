```python
from functools import cache
from itertools import combinations
from math import comb, factorial
from time import monotonic
import numpy as np
import sympy as sp

# Extend only the two patterns that passed every grouped prefix through rank 32.
z = sp.Symbol("z")
start = monotonic()

@cache
def separators(r):
    n, d = r-2, (r-1)//2
    A, f = [1], [1]+[0]*n
    for j in range(1,n+1):
        A = [((k+1)*A[k] if k<len(A) else 0)
             + ((j-k)*A[k-1] if k else 0) for k in range(j)]
        c = comb(n,j)
        for k,v in enumerate(A):
            f[k+1] += c*v
    g = []
    for k in range(n//2+1):
        g.append(f[k]-sum(c*comb(n-2*i,k-i) for i,c in enumerate(g)))
    P = sp.Poly.from_list([(-1)**k*g[k] for k in reversed(range(len(g)))],z)
    Q = 1 << 180
    roots = P.intervals(eps=sp.Rational(1,4*Q))
    assert len(roots)==P.degree() and all(m==1 and a>0 for (a,b),m in roots)
    W = []
    for j,((a,b),_) in enumerate(roots[:d-1],1):
        l,u = int(sp.floor(a*Q)), int(sp.ceiling(b*Q))
        W.append(tuple((-1)**(j+k)*(l if (j+k)%2==0 else u)**k*Q**(d-k)
                       for k in range(d+1)))
    return W,P,[ab for ab,m in roots[:d-1]]

def exact_sign(c,j,P,iv):
    F = sp.Poly.from_list([(-1)**(j+k)*c[k] for k in reversed(range(len(c)))],z)
    a,b = iv
    if a==b:
        return int(sp.sign(F.eval(a)))
    G = P.gcd(F)
    if G.degree() and G.count_roots(a,b):
        return 0
    while F.count_roots(a,b):
        a,b = P.refine_root(a,b,steps=12)
    return int(sp.sign(F.eval((a+b)/2)))

def profile(s,ds,h,width):
    layers = [1]*s
    for pos,d in zip(h,ds):
        layers[pos-1] += d
    D,A,n = [1],[0],layers[0]
    for b in layers[1:]:
        n += b
        tail,left = sum(D)+sum(A),0
        nd,na = [],[]
        for j in range(1,n-b+2):
            c = 1 if b==1 else comb(n-j,b-1)
            nd.append(tail if b==1 else c*tail)
            na.append((left if b==1 else c*left)<<width)
            if j<=len(D):
                left += D[j-1]
                tail -= D[j-1]+A[j-1]
        D,A = nd,na
    bymin = [d+a for d,a in zip(D,A)]
    v,total,ans = sum(bymin),0,[]
    for t in range(n+1):
        total += v
        ans.append(total)
        if t<len(bymin):
            v -= bymin[t]
    return ans

def test(r,ds):
    s,p,k,d = r-1,r+2,len(ds),(r-1)//2
    width = ((p+1)*factorial(p)*comb(s,k)).bit_length()+1
    mask = (1<<width)-1
    W,P,iv = separators(r)
    partial = [{} for _ in ds]
    fallbacks = 0
    groups = 0
    for h in reversed(list(combinations(range(1,s+1),k))):
        if monotonic()-start>273:
            return "time",groups,fallbacks
        row = profile(s,ds,h,width)
        for i in range(k):
            if h[i] < (h[i+1]-1 if i+1<k else s):
                up = h[:i]+(h[i]+1,)+h[i+1:]
                row = list(map(int.__add__,row,partial[i].pop(up)))
            if h[i] > (h[i-1]+1 if i else 1):
                partial[i][h] = row
        C = [[(v>>(width*i)) & mask for i in range(d+1)] for v in row]
        assert row[-1]>>(width*(d+1))==0 and C[0][0]>0 and C[0][-1]>0

        # Exact fixed-point lower bounds in int64. Scale each coefficient
        # column by a power of two. The last prefix bounds all previous ones.
        # Mantissas have at most 26 bits, and (d+1)*2^54 < 2^63.
        shifts = [max(0,v.bit_length()-26) for v in C[-1]]
        M = np.array([[v>>b for v,b in zip(c,shifts)] for c in C],dtype=np.int64)
        weights,errors = [],[]
        for w in W:
            scaled = [v<<b for v,b in zip(w,shifts)]
            shift = max(0,max(abs(v).bit_length() for v in scaled)-26)
            u = [v>>shift for v in scaled]
            weights.append(u)
            errors.append(sum(min(0,v) for v,b in zip(u,shifts) if b))
        LB = M @ np.array(weights,dtype=np.int64).T + np.array(errors,dtype=np.int64)
        for t,j in zip(*np.nonzero(LB<=0)):
            t,j = int(t),int(j)
            fallbacks += 1
            if sum(v*w for v,w in zip(C[t],W[j]))<=0:
                sg = exact_sign(C[t],j+1,P,iv[j])
                if sg<=0:
                    return "fail",h,t,j+1,sg,C[t]
        groups += 1
    assert groups==comb(s,k) and not any(partial)
    return "pass",groups*(p+1)*(d-1),fallbacks

for ds in ((3,),(1,2)):
    passed,checks,fb = [],0,0
    for r in range(33,77):
        ans = test(r,ds)
        if ans[0]!="pass":
            print("stopping",ds,"rank",r,ans,flush=True)
            break
        passed.append(r)
        checks += ans[1]
        fb += ans[2]
        if r%8==0 or r==76:
            print("through",r,ds,"exact signs",checks,"fallbacks",fb,flush=True)
    print("completed ranks",ds,passed,"total signs",checks,flush=True)
    if monotonic()-start>270:
        break
```
