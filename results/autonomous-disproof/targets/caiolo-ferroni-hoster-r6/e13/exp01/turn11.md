```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, factorial
import numpy as np
import sympy as sp

# Complete the two interrupted sign censuses: do the failures persist at
# positive prefixes, or were they confined to prefix zero?
z = sp.Symbol("z")
R = 32
width = 8 * (((R+3)*factorial(R+2)*comb(R-1,3)).bit_length()//8 + 1)
mask = (1 << width)-1

@cache
def separators(r):
    n,d = r-2,(r-1)//2
    f,A = [1]+[0]*n,[1]
    for j in range(1,n+1):
        A = [((k+1)*A[k] if k<len(A) else 0)
             + ((j-k)*A[k-1] if k else 0) for k in range(j)]
        c = comb(n,j)
        for k,v in enumerate(A):
            f[k+1] += c*v
    g = []
    for k in range(n//2+1):
        g.append(f[k]-sum(v*comb(n-2*i,k-i) for i,v in enumerate(g)))
    P = sp.Poly.from_list([(-1)**i*g[i] for i in reversed(range(len(g)))],z)
    Q = 1 << 124
    iv = P.intervals(eps=sp.Rational(1,4*Q))
    assert len(iv)==P.degree() and all(m==1 and a>0 for (a,b),m in iv)
    out = []
    for j,((a,b),_) in enumerate(iv[:d-1],1):
        l,u = int(sp.floor(a*Q)),int(sp.ceiling(b*Q))
        def weights(lower):
            return tuple((-1)**(j+i)*(l if ((j+i)%2==0)==lower else u)**i*Q**(d-i)
                         for i in range(d+1))
        out.append((weights(True),weights(False),(a,b)))
    return P,out

def advance(state,b):
    D,A = state
    n = len(D)
    if not n:
        return [1]+[0]*(b-1),[0]*b
    tail,left = sum(D)+sum(A),0
    nd,na = [],[]
    for i in range(n+1):
        c = 1 if b==1 else comb(n+b-1-i,b-1)
        nd.append(tail if c==1 else c*tail)
        na.append((left if c==1 else c*left)<<width)
        if i<n:
            left += D[i]
            tail -= D[i]+A[i]
    return nd+[0]*(b-1),na+[0]*(b-1)

def merge(a,b):
    return tuple(list(map(int.__add__,u,v)) for u,v in zip(a,b))

def prefixes(state):
    D,A = state
    v = sum(D)+sum(A)
    out = [v]
    for a,b in zip(D,A):
        v -= a+b
        out.append(v+out[-1])
    return out

def unpack(v,d):
    assert not (v >> (width*(d+1)))
    return tuple((v>>(width*i)) & mask for i in range(d+1))

def setup(r,state):
    d = (r-1)//2
    maxima = unpack(prefixes(state)[-1],d)
    shifts = [max(0,c.bit_length()-26) for c in maxima]
    weights,errors = [],[]
    for lo,hi,iv in separators(r)[1]:
        v = [w<<q for w,q in zip(lo,shifts)]
        cut = max(0,max(abs(w).bit_length() for w in v)-26)
        u = [w>>cut for w in v]
        weights.append(u)
        errors.append(sum(min(0,w) for w,q in zip(u,shifts) if q))
    size = width//8
    stride = size*(d+1)+8
    off = np.array([i*size+q//8 for i,q in enumerate(shifts)])
    rem = np.array([q%8 for q in shifts],dtype=np.uint64)
    return stride,off,rem,np.array(weights,dtype=np.int64).T,np.array(errors,dtype=np.int64)

def unresolved_sign(c,j,P,iv):
    f = sp.Poly.from_list([(-1)**(j+i)*c[i] for i in reversed(range(len(c)))],z)
    a,b = iv
    if a==b:
        return int(sp.sign(f.eval(a)))
    if P.gcd(f).count_roots(a,b):
        return 0
    while f.count_roots(a,b):
        a,b = P.refine_root(a,b,steps=12)
    return int(sp.sign(f.eval((a+b)/2)))

def run(ds):
    k = len(ds)
    stats = defaultdict(Counter)
    negprefix,negsep = Counter(),Counter()
    first_positive_prefix = None
    largest_prefix = None
    saved = {}
    for i in range(1,R-k+1):
        base,one,two,three = ([],[]),None,{},{}
        for s in range(1,R):
            if k==3:
                for j,prev in two.items():
                    new = advance(prev,ds[2]+1)
                    for l in range(j+1,s):
                        three[j,l] = merge(advance(three[j,l],1),new)
                    three[j,s] = new
            if one is not None:
                new = advance(one,ds[1]+1)
                for j in range(i+1,s):
                    two[j] = merge(advance(two[j],1),new)
                two[s] = new
            if s>=i:
                new = advance(base,ds[0]+1)
                one = new if one is None else merge(advance(one,1),new)
            base = advance(base,1)
            r,p,d = s+1,s+3,s//2
            if r<5 or s<i+k-1:
                continue
            table = three if k==3 else two
            if i==1:
                saved[r] = setup(r,table[min(table)])
            stride,off,rem,U,err = saved[r]
            P,W = separators(r)
            items = list(table.items())
            for ix in range(0,len(items),48):
                batch = items[ix:ix+48]
                rows = [prefixes(st) for key,st in batch]
                assert all(len(row)==p+1 and row[0]&mask and row[0]>>(width*d)
                           for row in rows)
                raw = b"".join(v.to_bytes(stride,"little") for row in rows for v in row)
                windows = np.ndarray((len(rows)*(p+1),stride-7),dtype="<u8",
                                     buffer=raw,strides=(stride,1))
                M = ((windows[:,off] >> rem) & ((1<<26)-1)).astype(np.int64)
                LB = M@U + err
                st = stats[r]
                st["signs"] += LB.size
                st["groups"] += len(rows)
                bad_groups = set()
                for row_index,j0 in zip(*np.nonzero(LB<=0)):
                    g,t = divmod(int(row_index),p+1)
                    j = int(j0)+1
                    c = unpack(rows[g][t],d)
                    lo,hi,iv = W[j-1]
                    if sum(map(int.__mul__,lo,c))>0:
                        continue
                    sg = (-1 if sum(map(int.__mul__,hi,c))<0
                          else unresolved_sign(c,j,P,iv))
                    if sg>0:
                        continue
                    key = batch[g][0]
                    h = (i,)+((key,) if k==2 else key)
                    bad_groups.add(g)
                    if sg==0:
                        st["zero"] += 1
                        continue
                    st["negative"] += 1
                    negprefix[t] += 1
                    negsep[j] += 1
                    witness = (r,h,t,j)
                    if t and (first_positive_prefix is None or witness<first_positive_prefix):
                        first_positive_prefix = witness
                    if largest_prefix is None or t>largest_prefix[2]:
                        largest_prefix = witness
                st["failing groups"] += len(bad_groups)
    total = Counter()
    for r in range(5,R+1):
        st = stats[r]
        expected = comb(r-1,k)*(r+3)*((r-1)//2-1)
        assert st["signs"]==expected and st["groups"]==comb(r-1,k)
        total.update(st)
    print("pattern",ds,"full rank 5-32 census",dict(total),flush=True)
    print("negative signs by rank",[(r,stats[r]["negative"]) for r in range(5,R+1)])
    print("negative signs by prefix",sorted(negprefix.items()))
    print("negative signs by separator",sorted(negsep.items()))
    print("first positive-prefix failure",first_positive_prefix,
          "largest-prefix witness",largest_prefix,flush=True)

run((2,1))
run((1,1,1))
```
