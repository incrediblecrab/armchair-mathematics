```python
from itertools import product, accumulate
from math import comb
from time import monotonic

def binary(r):
    n, A, S = 6*r, 4*r, 3*r-1
    bound = max(sum(comb(n,i)*(comb(n-s-i,s-i) +
                    (comb(n-s-i-1,s-i-1) if i<s else 0))
                    for i in range(s+1)) for s in range(S+1))
    w = (bound.bit_length()+8)//8
    b = 8*w
    stride = (A+1)*b
    D = 1+sum(comb(j*r,2) for j in (1,2,3))+n*n//4
    L = stride*D
    mask = (1<<L)-1
    words = {h:list(product((0,1),repeat=h)) for h in (1,2,3)}
    dp = {u:[int(i==sum(u)) for i in range(S+1)] for u in words[1]}
    levels = [1,0,0]
    rows = [1]*r+[2]*r+[3]*r
    for h,l in zip(rows,rows[1:]):
        nd = {v:[0]*(S+1) for v in words[l]}
        for u,src in dp.items():
            for v,dst in nd.items():
                inv = sum((u[i]>u[j])+(u[j]>v[i])-(u[i]>v[i])
                          for j in range(h) for i in range(j))
                maj = sum(levels[i] for i in range(h) if u[i]>v[i])
                shift = (comb(h,2)-inv)*b+maj*stride
                add = sum(v)
                for i in range(S+1-add):
                    if src[i]:
                        dst[i+add] += src[i]<<shift
        dp = nd
        for j in range(l):
            levels[j] += 1
    M = [0]*(S+1)
    for u,p in dp.items():
        inv = sum(u[i]>u[j] for j in range(3) for i in range(j))
        for i,v in enumerate(p):
            M[i] += v<<((3-inv)*b)
    assert M[0] == 1<<(A*b)
    ans = []
    for j in range(S+1):
        packed = z = M[j]&mask
        for h in range(1,S-j+1):
            z = (z-(z<<((n-2*j-h+1)*stride)))&mask
            step = h*stride
            while step<L:
                z = (z+(z<<step))&mask
                step *= 2
            M[j+h] = (M[j+h]-z)&mask
        raw = packed.to_bytes(L//8,"little")
        f = {}
        carry = 0
        for i in range((A+1)*D):
            v = carry+int.from_bytes(raw[i*w:(i+1)*w],"little")
            carry = int(v >= 1<<(b-1))
            v -= carry<<b
            if v:
                y,x = divmod(i,A+1)
                f[x,y] = v
        ans.append(f)
    assert ans[0] == {(A,0):1}
    return ans

def remove_common(f,s):
    low = min(a for a,b in f)
    high = max(a for a,b in f)
    B = max(b for a,b in f)
    rows = [[f.get((a,b),0) for b in range(B+1)] for a in range(low,high+1)]
    v = 0
    while v<s and all(sum(p)==0 for p in rows):
        rows = [list(accumulate(p))[:-1] for p in rows]
        v += 1
    return low,v,{(a,b):z for a,p in enumerate(rows) for b,z in enumerate(p) if z}

def specialized(f,k,m):
    p = [0]*(1+max(a*k+b for a,b in f))
    for (a,b),v in f.items():
        p[a*k+b] += v
    for _ in range(m):
        p = list(accumulate(p))
        assert not p.pop()
    return p

def restore(p,n,s):
    for j in (*range(1,s+1),*range(1,n-2*s+1)):
        z = list(accumulate(p+[0]*(j-1)))
        p = [v-(z[i-j] if i>=j else 0) for i,v in enumerate(z)]
    return p

def newton_nonnegative(v):
    while v:
        if v[0]<0:
            return False
        v = [y-x for x,y in zip(v,v[1:])]
    return True

def endpoints_and_coverage(p,w):
    lo = next(i for i,v in enumerate(p) if v)
    hi = len(p)-1-next(i for i,v in enumerate(reversed(p)) if v)
    if 0 not in p[lo:hi+1]:
        return lo,hi,True
    last = lo
    for i in range(lo+1,hi+1):
        if p[i]:
            if i-last>w+1:
                return lo,hi,False
            last = i
    return lo,hi,True

def certificate(r,s,f):
    n = 6*r
    low,v,f = remove_common(f,s)
    A = max(a for a,b in f)
    B = max(b for a,b in f)
    m = s-v
    assert m>0
    K = B+1
    expected_low = 4*r-2*min(s,r)-min(max(0,s-r),r)
    expected_top = comb(n-s,2)+comb(s,2)
    w = comb(s,2)+comb(n-2*s,2)
    H = {}
    count = 0
    endpoints = True
    solid = True
    for k in range(1,K+m):
        p = specialized(f,k,m)
        if min(p)<0:
            h = restore(p,n,s)
            d = next((i for i,z in enumerate(h) if z<0),None)
            raise ArithmeticError(("full negative",r,s,k,low*k+d,h[d])
                                  if d is not None else ("reduced negative only",r,s,k))
        if k<=K:
            lo,hi,covered = endpoints_and_coverage(p,w)
            solid &= covered
            endpoints &= (low*k+lo,low*k+hi+w)==(expected_low*k,4*r*k+expected_top)
        if k<K:
            count += len(p)
        else:
            H[k] = p+[0]*(A*k+B+1-len(p))
        if r>=9 and s==3*r-1 and k==2*r+1:
            h = restore(p,n,s)
            l,u,_ = endpoints_and_coverage(h,0)
            print("full sample r,s,k, support, middle degree/value, edges:",
                  r,s,k,(low*k+l,low*k+u),low*k+(l+u)//2,h[(l+u)//2],
                  h[l:l+3],h[u-2:u+1],flush=True)

    # For k>=K the outer q-rows determine the endpoints without overlap.
    endpoints &= (low==expected_low and min(b for a,b in f if a==0)==0
                  and low+A==4*r and max(b for a,b in f if a==A)-m+w==expected_top)
    for a in range(A+1):
        for u in range(B+1):
            assert newton_nonnegative([H[k][a*k+u] for k in range(K,K+m)]), (
                "inconclusive reduced line",r,s,a,u)
    for a in range(A):
        g = [[H[K+x+y][a*(K+x+y)+B+x] for y in range(m-x)] for x in range(m)]
        # A positive constant here means the entire lengthening gap is
        # strictly positive. Elsewhere positives at K persist on their
        # lines, so restoring the factorials still fills any old holes.
        solid &= g[0][0]>0
        while g:
            assert newton_nonnegative(g[0]), ("inconclusive reduced gap",r,s,a)
            g = [[t-z for z,t in zip(row,nxt)] for row,nxt in zip(g,g[1:])]
    return (count,(A+1)*(B+1),A),v,bool(endpoints),bool(solid)

start = monotonic()
for r in range(2,11):
    t0 = monotonic()
    fs = binary(r)
    totals = [0,0,0]
    vals,unproved_edges,unproved_support = [],[],[]
    for s,f in enumerate(fs[1:],1):
        res,v,edges,solid = certificate(r,s,f)
        totals = [x+y for x,y in zip(totals,res)]
        vals.append(v)
        if not edges:
            unproved_edges.append(s)
        if not solid:
            unproved_support.append(s)
    print("ALL k",r,"targets",len(fs)-1,"finite entries, lines, gaps",totals,
          "common (1-t) orders",vals,"unproved endpoint formula",unproved_edges,
          "unproved gapless",unproved_support,"seconds",round(monotonic()-t0,2),
          flush=True)
    if monotonic()-start>210:
        break
```
