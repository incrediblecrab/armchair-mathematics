```python
from collections import Counter
from fractions import Fraction
from math import comb
from random import Random
from time import monotonic
import numpy as np

start = monotonic()
deadline = start + 255
seeds = [((9,8,7,6,5,3,1),(5,3,1)), ((16,15,14,8,6,5,3,1),(9,8,7))]

def eligible(T,M):
    return (len(T)-len(M)>=2 and T[1]==T[0]-1
            and all(a<b for a,b in zip(M,T))
            and all(a<=b for a,b in zip(M,T[1:])))

def count(T,M):
    w = T[0]
    f = [1]*(w+2)
    for i in reversed(range(len(T))):
        low = M[i] if i<len(M) else 0
        acc = 0
        g = []
        for a in range(w+1):
            if low<=a<=T[i]:
                acc += f[a]
            g.append(acc)
        f = [g[0]]+g
    return f[w+1]

def table(T,M,N):
    h,w = len(T),T[0]
    low = M+(0,)*(h-len(M))
    R = np.empty((N,h),dtype=np.int16)
    row = [0]*h
    t = 0
    def rec(i,prev):
        nonlocal t
        if i==h:
            R[t] = row
            t += 1
            return
        for a in range(low[i],min(T[i],max(0,prev-1))+1):
            row[i] = a
            rec(i+1,a)
    rec(0,w+1)
    assert t==N
    bits = np.array([0]+[1<<i for i in range(w)],dtype=np.int64)
    keys = bits[R].sum(axis=1)
    assert np.all(keys[:-1]<keys[1:])
    return R,low,bits,keys

def groups(R,low,bits,keys,right):
    E = []
    for i in reversed(range(int(right),len(low))):
        a = R[:,i]
        tail = R[:,i+1] if i+1<len(low) else 0
        hi = np.flatnonzero((a>low[i]) & ((tail==0) | (tail<a-1)))
        k = keys[hi]-bits[a[hi]]+bits[a[hi]-1]
        lo = keys.searchsorted(k)
        assert np.array_equal(keys[lo],k)
        if right:
            for j in np.unique(a[hi])[::-1]:
                sel = a[hi]==j
                E.append((lo[sel],hi[sel]))
        else:
            E.append((lo,hi))
    return E

def kernel(T,M,N):
    R,low,bits,keys = table(T,M,N)
    w,h = T[0],len(T)
    m = sum(T)-sum(M)
    cut = int(R[:,0].searchsorted(w))
    A = groups(R[:cut],low,bits,keys[:cut],False)
    B = groups(R[cut:],low,bits,keys[cut:],True)
    dest = bits[np.minimum(R[cut:],w-1-np.arange(h))].sum(axis=1)
    proj = keys[:cut].searchsorted(dest)
    assert np.array_equal(keys[proj],dest)
    a,b = np.zeros(cut,dtype=object),np.zeros(N-cut,dtype=object)
    a[0] = b[-1] = 1
    gs = []
    for k in range(m):
        if monotonic()>deadline:
            return None
        gs.append((-1)**k*int(a[proj] @ b))
        if k+1<m:
            for lo,hi in A:
                a[hi] -= a[lo]
            for lo,hi in B:
                b[lo] += b[hi]
    C = [sum(comb(m,j-k)*gs[k] for k in range(j+1)) for j in range(m)]
    if not any(C):
        return [0]
    while len(C)>1:
        Q = [C[0]]
        for x in C[1:-1]:
            Q.append(x-Q[-1])
        if Q[-1]!=C[-1]:
            break
        C = Q
    return C

def moment(C,p=0,r=0):
    d = len(C)-1+p+r
    return sum(Fraction(c,(d+1)*comb(d,p+j)) for j,c in enumerate(C) if c)

def negative(C):
    import sympy as sp
    j = next(i for i,c in enumerate(C) if c)
    P = sp.Poly.from_list(C[j:][::-1],sp.Symbol('y'),domain=sp.ZZ)
    eps = sp.Rational(1,8)
    while True:
        roots = [iv for iv,_ in P.intervals(inf=0,eps=eps)]
        if (not roots or (roots[0][0]>0 and
                all(a[1]<b[0] for a,b in zip(roots,roots[1:])))):
            break
        eps /= 4
    left = sp.Integer(0)
    for lo,hi in roots+[(None,None)]:
        y = left+1 if lo is None else (left+lo)/2
        if P.eval(y)<0:
            return Fraction(int(y.p),int(y.p+y.q))
        left = hi
    return None

for (T,M),d,j,V in zip(seeds,[16,21],[5,12],[(1,9,36,192,16,2),(50,12,2)]):
    C = kernel(T,M,count(T,M))
    assert C==[0]*j+list(V)+[0]*(d+1-j-len(V))
print("both seed kernels matched",flush=True)

# Lift both seeds by inserting long leading staircases, then edit BOTH
# boundaries independently. This targets tall right columns and large cores.
def edit(parts,bound,frozen,rng):
    S = set(parts)
    for _ in range(rng.choice((1,1,2))):
        options = sorted(S-set(frozen))
        if options and rng.randrange(5):
            a = rng.choice(options)
            adj = [a+d for d in (-4,-3,-2,-1,1,2,3,4)
                   if 1<=a+d<=bound and a+d not in S]
            S.remove(a)
            if adj and rng.randrange(4):
                S.add(rng.choice(adj))
        else:
            adj = sorted(set(range(1,bound+1))-S)
            if adj:
                S.add(rng.choice(adj))
    return tuple(sorted(S,reverse=True))

ws = (24,20,23,21,22)
buckets = {}
for w in ws:
    for f,(T0,M0) in enumerate(seeds):
        s = w-T0[0]
        base = tuple(range(w,T0[0],-1))+T0
        rng = Random(7100400+10*w+f)
        for _ in range(1200):
            q = s+rng.choice((-2,-1,0,0,1,2))
            inner = tuple(range(M0[0]+q,M0[0],-1))+M0
            T = edit(base,w,(w,w-1),rng)
            M = edit(inner,w-1,(),rng)
            if T==base or M==inner or not eligible(T,M):
                continue
            m = sum(T)-sum(M)
            if m<60:
                continue
            N = count(T,M)
            cut = next((i for i,v in enumerate((22000,95000,235000)) if N<=v),None)
            if cut is not None:
                buckets.setdefault((w,f,cut),{})[T,M] = (m,N)
for b,D in list(buckets.items()):
    buckets[b] = sorted(((m,N,T,M) for (T,M),(m,N) in D.items()),reverse=True)
print("candidate counts by ideal bracket",
      [sum(len(V) for (w,f,c),V in buckets.items() if c==k) for k in range(3)],flush=True)

stats,byw,byf = Counter(),Counter(),Counter()
seen = set()
recs = {}
stop = False
for rank in range(20):
    for w in ws:
        for f in (0,1):
            for cut in (1,0,2):
                V = buckets.get((w,f,cut),())
                if rank>=len(V):
                    continue
                m,N,T,M = V[rank]
                if (T,M) in seen:
                    continue
                if monotonic()>deadline-3:
                    stop = True
                    break
                C = kernel(T,M,N)
                if C is None:
                    stop = True
                    break
                seen.add((T,M))
                byw[w] += 1
                byf[f] += 1
                stats['actual_degree_entries'] += len(C)
                stats['negative_entries'] += sum(c<0 for c in C)
                stats['over_95000_ideals'] += int(N>95000)
                stats['at_least_90_cells'] += int(m>=90)
                if any(C) and min(C)>=0:
                    stats['nonzero_nonnegative_basis'] += 1
                elif not any(C):
                    stats['zero_kernels'] += 1
                else:
                    stats['mixed_or_negative'] += 1
                    x = negative(C)
                    if x is not None:
                        d = len(C)-1
                        print("NEGATIVE",T,M,"basis",C,"x",x,"K(x)",
                              sum(c*x**j*(1-x)**(d-j) for j,c in enumerate(C)),flush=True)
                        n = 1
                        from math import prod
                        while True:
                            p,r = n*x.numerator,n*(x.denominator-x.numerator)
                            num = sum(c*prod(range(p+1,p+j+1))*prod(range(r+1,r+d-j+1))
                                      for j,c in enumerate(C) if c)
                            if num<0:
                                print("negative scaled beta moment",num,"p,r",p,r,flush=True)
                                break
                            n *= 2
                        stop = True
                        break
                h = sum(a==w-i for i,a in enumerate(T))
                for label,val in (('cells',m),('ideal_count',N),('actual_degree',len(C)-1),
                                  ('right_column_height',h)):
                    if label not in recs or val>recs[label][0]:
                        recs[label] = val,(T,M,m,N,h,len(C)-1,
                                         [(j,c) for j,c in enumerate(C) if c],moment(C))
            if stop:
                break
        if stop:
            break
    if stop:
        break
print("distinct",len(seen),"widths",sorted(byw.items()),"origins",dict(byf),"stats",dict(stats))
print("record format: outer, inner, cells, ideals, right-column height, degree, nonzero basis, integral")
for label,(_,data) in recs.items():
    print(label,data)
```
