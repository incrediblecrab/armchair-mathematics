```python
from itertools import combinations
from math import comb, factorial
from time import monotonic
import sympy as sp

z = sp.Symbol("z")
patterns = ((3,), (2,1), (1,2), (1,1,1))

def separators(r):
    n, d = r-2, (r-1)//2
    f, A = [1]+[0]*n, [1]
    for j in range(1,n+1):
        A = [((k+1)*A[k] if k<len(A) else 0)
             + ((j-k)*A[k-1] if k else 0) for k in range(j)]
        for k,v in enumerate(A):
            f[k+1] += comb(n,j)*v
    g = []
    for k in range(n//2+1):
        g.append(f[k]-sum(v*comb(n-2*i,k-i) for i,v in enumerate(g)))
    P = sp.Poly.from_list([(-1)**k*g[k] for k in reversed(range(len(g)))],z)
    Q = 1 << 84
    iv = P.intervals(eps=sp.Rational(1,4*Q))
    assert len(iv)==P.degree() and all(m==1 and a>0 for (a,b),m in iv)
    out = []
    for j,((a,b),_) in enumerate(iv[:d-1],1):
        l,u = int(sp.floor(a*Q)), int(sp.ceiling(b*Q))
        def weights(low):
            return [(-1)**(j+k)*(l if ((j+k)%2==0)==low else u)**k*Q**(d-k)
                    for k in range(d+1)]
        out.append((weights(True),weights(False),(a,b)))
    return P,out

def profile(s,ds,h,width):
    layers = [1]*s
    for i,d in zip(h,ds):
        layers[i-1] += d
    D,A,n = [1],[0],layers[0]
    for b in layers[1:]:
        n += b
        tail,left = sum(D)+sum(A),0
        nd,na = [],[]
        for j in range(1,n-b+2):
            c = comb(n-j,b-1)
            nd.append(c*tail)
            na.append((c*left)<<width)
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

def exact_fallback(c,j,P,iv):
    poly = sp.Poly.from_list([(-1)**(k+j)*c[k] for k in reversed(range(len(c)))],z)
    a,b = iv
    if a==b:
        return int(sp.sign(poly.eval(a)))
    G = P.gcd(poly)
    if G.degree() and G.count_roots(a,b):
        return 0
    while True:
        if not poly.count_roots(a,b):
            return int(sp.sign(poly.eval((a+b)/2)))
        a,b = P.refine_root(a,b,steps=8)

def test(r,ds,P,W):
    s,p,k,d = r-1,r+2,len(ds),(r-1)//2
    width = ((p+1)*factorial(p)*comb(s,k)).bit_length()+1
    mask = (1<<width)-1
    partial = [{} for _ in ds]
    checked = 0
    for h in reversed(list(combinations(range(1,s+1),k))):
        row = profile(s,ds,h,width)
        for i in range(k):
            if h[i] < (h[i+1]-1 if i+1<k else s):
                up = h[:i]+(h[i]+1,)+h[i+1:]
                row = list(map(int.__add__,row,partial[i].pop(up)))
            if h[i] > (h[i-1]+1 if i else 1):
                partial[i][h] = row
        for t,enc in enumerate(row):
            c = [(enc>>(width*i)) & mask for i in range(d+1)]
            assert c[0] and c[d] and enc>>(width*(d+1))==0
            for j,(low,high,iv) in enumerate(W,1):
                checked += 1
                if sum(map(int.__mul__,c,low))>0:
                    continue
                sg = -1 if sum(map(int.__mul__,c,high))<0 else exact_fallback(c,j,P,iv)
                if sg<=0:
                    return checked,(h,t,j,sg),c
    assert not any(partial)
    assert checked == comb(s,k)*(p+1)*(d-1)
    return checked,None,None

start = monotonic()
first, checked_total = {}, 0
print("pattern order",patterns,"; witness = (lower positions,prefix,separator,signed sign)",flush=True)
for r in range(5,33):
    P,W = separators(r)
    result = []
    for ds in patterns:
        checked,miss,c = test(r,ds,P,W)
        checked_total += checked
        result.append(miss or "all pass")
        if miss and ds not in first:
            first[ds] = (r,miss,c,P.all_coeffs())
            print("first failure of pattern",ds,first[ds],flush=True)
    print(r,result,"cumulative exact sign decisions",checked_total,flush=True)
    if monotonic()-start>255:
        print("stopped after complete rank",r,flush=True)
        break
```
