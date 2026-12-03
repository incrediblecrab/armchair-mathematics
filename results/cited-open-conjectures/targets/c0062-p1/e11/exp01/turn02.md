```python
from collections import Counter
from functools import cache
from itertools import accumulate, product
from math import comb
from time import monotonic
import numpy as np

n = 15
seed, target = (7,5,3), (5,4,3,2,1)

def trim(p):
    return tuple(x for x in p if x)

def stat(p):
    return sum(i*x for i,x in enumerate(p))

def arm(p):
    return sum(comb(x,2) for x in p)

def inter(p,u):
    v = u+(0,)*max(0,len(p)-len(u))
    return len(u)<=len(p) and all(a>=b>=c for a,b,c in zip(p,v,p[1:]+(0,)))

@cache
def strips(p):
    out = []
    for v in product(*(range(b,a+1) for a,b in zip(p,p[1:]+(0,)))):
        r = sum(p)-sum(v)
        if r:
            cols = {j for a,b in zip(p,v) for j in range(b+1,a+1)}
            phi = tuple(p.count(j) for j in cols if j+1 not in cols)
            assert all(phi)
            out.append((r,trim(v),phi))
    return out

@cache
def psi(p,u):
    assert inter(p,u)
    v = u+(0,)*(len(p)-len(u))
    cols = {j for a,b in zip(p,v) for j in range(b+1,a+1)}
    f = Counter()
    for i,(a,b) in enumerate(zip(p,v)):
        if a==b:
            continue
        for j in range(1,b+1):
            if j in cols:
                continue
            l = sum(s>=j for s in v[i+1:])
            L = sum(s>=j for s in p[i+1:])
            # b_u(s) / b_p(s): the outer hook ratio is inverted.
            f[b-j,l+1] += 1
            f[b-j+1,l] -= 1
            f[a-j,L+1] -= 1
            f[a-j+1,L] += 1
    return tuple((a,b,e) for (a,b),e in f.items() if e)

def extract(mu):
    stride = n+stat(mu)+1
    R = comb(len(mu),2)
    U = (2*len(mu))**n * comb(stat(mu)+R,R) * 2**min(R,stat(mu))
    width = ((2*U+1).bit_length()+7)//8
    w = 8*width
    digits = (comb(n-2,2)+1)*stride
    L = w*digits
    mask, B = (1<<L)-1, 1<<w
    def times(v,s):
        return (v-(v<<s)) & mask if s<L else v
    def divide(v,s):
        assert s>0
        while s<L:
            v = (v+(v<<s)) & mask
            s *= 2
        return v
    def weighted(v,p,u):
        for a,b,e in psi(p,u):
            s = (a*stride+b)*w
            op = times if e>0 else divide
            for _ in range(abs(e)):
                v = op(v,s)
        return v
    @cache
    def geom(p,ex):
        if not ex:
            assert not p
            return 1
        z,c = 0,ex[-1]
        for r,u,phi in strips(p):
            if r<=c:
                v = geom(u,ex[:-1]+((c-r,) if r<c else ()))
                for m in phi:
                    v = times(v,m*w)
                z += v << ((c-r)*stride*w)
        return divide(z & mask,c*stride*w)
    H,ans = {},{}
    for c in range(n//3+1):
        two = {}
        for b in range((n-c)//2+1):
            a = n-c-b
            ab = trim((a,b))
            ex = tuple(sorted(trim((a,b,c)),reverse=True))
            v = geom(mu,ex)
            for pair,h in two.items():
                if inter(pair,(a,)):
                    v -= weighted(h,pair,(a,))
            two[ab] = v = v & mask
            if b<c:
                continue
            p = trim((a,b,c))
            for prev,h in H.items():
                if (prev[2] if len(prev)==3 else 0)<c and inter(prev,ab):
                    v -= weighted(h,prev,ab)
            H[p] = v = v & mask
            if not c:
                continue
            for i,a0 in enumerate(p):
                for j in range(1,a0+1):
                    leg = sum(s>=j for s in p[i+1:])
                    v = times(v,((a0-j+1)*stride+leg)*w)
            raw = v.to_bytes(width*digits,'little')
            A,carry = {},0
            for ix in range(digits):
                s = int.from_bytes(raw[ix*width:(ix+1)*width],'little')+carry
                carry = int(s>=B//2)
                s -= B*carry
                if s:
                    ij = divmod(ix,stride)
                    assert ij[0]<=arm(p) and abs(s)<=U, (p,mu,ij,s)
                    A[ij] = s
            ans[p] = A
    geom.cache_clear()
    return ans

def quotient(A,k):
    v = [0]*(1+max(k*i+j for i,j in A))
    for (i,j),a in A.items():
        v[k*i+j] += a
    for _ in range(n):
        v = list(accumulate(v))
        assert v.pop()==0, ("nonzero remainder",k)
    return v

def test(p,mu,A,verbose=False):
    dominated = all(sum(p[:i])>=sum(mu[:i]) for i in range(1,len(mu)+1))
    assert bool(A)==dominated, (p,mu)
    if not A:
        return (0,0,0,0,0,0,0)
    N,M = max(i for i,j in A), max(j for i,j in A)
    assert N==arm(p) and M==stat(mu)+n
    finite = gaps = np_pos = np_zero = np_neg = actual = 0
    witnesses, bands, bulk = [],[],[[] for x in range(n)]
    for k in range(1,M+n+1):
        v = quotient(A,k)
        assert len(v)-1==k*N+stat(mu) and v[-1]==1, (p,mu,k)
        if min(v)<0:
            bad = [(k,d,z) for d,z in enumerate(v) if z<0]
            actual += len(bad)
            witnesses += bad[:2]
        lo = next(i for i,z in enumerate(v) if z)
        if k<=M:
            gaps += v.count(0)-lo
            finite += sum(z>0 for z in v[lo:]) if min(v)<0 else len(v)-v.count(0)
        else:
            mat = np.array(v+[0]*((N+1)*k-len(v)),dtype=object).reshape(N+1,k)
            bands.append(mat[:,:M])
            for x in range(k-M):
                bulk[x].append(mat[:,M+x])
        if verbose and k in (1,2,3,10):
            mid = (lo+len(v)-1)//2
            print("seed k, support, endpoints, middle, sum:",k,(lo,len(v)-1),
                  (v[lo],v[-1]),(mid,v[mid]),sum(v),flush=True)
    def tally(x):
        nonlocal np_pos,np_zero,np_neg
        nonzero = np.count_nonzero(x)
        negatives = np.count_nonzero(x<0)
        np_pos += nonzero-negatives
        np_zero += x.size-nonzero
        np_neg += negatives
    bands = np.stack(bands)
    for r in range(n):
        tally(bands[0])
        bands = np.diff(bands,axis=0)
    rows = [np.stack(row) for row in bulk]
    for r in range(n):
        y = rows[0]
        for j in range(n-r):
            tally(y[0])
            y = np.diff(y,axis=0)
        rows = [b-a[:-1] for a,b in zip(rows,rows[1:])]
    if np_neg and not actual:
        for k in range(M+n+1,M+4*n+1):
            bad = [(k,d,z) for d,z in enumerate(quotient(A,k)) if z<0]
            actual += len(bad)
            witnesses += bad[:2]
    if verbose:
        low = min(i for i,j in A)
        print("seed bidegree, terms, negative terms:",(N,M),len(A),sum(z<0 for z in A.values()))
        print("seed lowest q row:",low,sorted((j,z) for (i,j),z in A.items() if i==low))
        print("seed finite positives/gaps; Newton +/0/-:",finite,gaps,np_pos,np_zero,np_neg)
    if np_neg or actual:
        print("REVIEW",p,mu,"Newton negatives",np_neg,"actual negatives",actual,witnesses[:4],flush=True)
    return (1,finite,gaps,np_pos,np_zero,np_neg,actual)

def partitions(s,cap):
    if s==0:
        yield ()
    for a in range(min(s,cap),0,-1):
        for u in partitions(s-a,a):
            yield (a,)+u

def search(targets,budget=225):
    t0 = monotonic()
    totals = [0]*7
    done = 0
    for mu in targets:
        block = extract(mu)
        assert len(block)==19
        subtotal = [0]*7
        for p in sorted(block,key=lambda p:p!=seed):
            result = test(p,mu,block[p],p==seed and mu==target)
            subtotal = [a+b for a,b in zip(subtotal,result)]
        totals = [a+b for a,b in zip(totals,subtotal)]
        done += 1
        print("target",mu,"nonzero, finite+, gaps, Newton+,0,-, actual-:",subtotal,
              "elapsed",round(monotonic()-t0,1),flush=True)
        if monotonic()-t0>budget:
            break
    print("TOTAL targets",done,"pairs",19*done,"statistics",totals,flush=True)

if __name__=="__main__":
    from pathlib import Path
    from tempfile import mkdtemp
    module = Path(mkdtemp(prefix="three_row_15_",dir="."))/"engine.py"
    if "__file__" in globals() and Path(__file__).is_file():
        module.write_bytes(Path(__file__).read_bytes())
        print("engine",module,flush=True)
    assert dict(((a,b),e) for a,b,e in psi((2,),(1,)))=={
        (0,1):1,(1,0):-1,(1,1):-1,(2,0):1}
    ps = list(partitions(n,n))
    ordered = [target]+sorted((p for p in ps if p!=target),
                               key=lambda p:(abs(stat(p)-stat(target)),p))
    search(ordered)
```
