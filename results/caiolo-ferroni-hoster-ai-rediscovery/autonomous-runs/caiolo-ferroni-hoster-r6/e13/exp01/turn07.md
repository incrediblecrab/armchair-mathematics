```python
from functools import cache
from itertools import accumulate
from math import comb, factorial
from time import monotonic
import numpy as np

start = monotonic()
patterns = ((3,), (1, 2))

def ev(g, a, k):
    # Numerator at a/2^k, with g in ascending order.
    y, sh = g[-1], k
    for v in g[-2::-1]:
        y = y*a + (v << sh)
        sh += k
    return y

@cache
def separators(r):
    n, d = r-2, (r-1)//2
    A, f = [1], [1]+[0]*n
    for j in range(1, n+1):
        A = [((k+1)*A[k] if k<len(A) else 0) +
             ((j-k)*A[k-1] if k else 0) for k in range(j)]
        c = comb(n, j)
        for k, v in enumerate(A):
            f[k+1] += c*v
    G = []
    for k in range(n//2+1):
        G.append(f[k]-sum(v*comb(n-2*i,k-i) for i,v in enumerate(G)))
    g = tuple((-1)**i*v for i,v in enumerate(G))

    # Degree-many strict sign brackets or exact dyadic roots certify
    # completeness. No approximate polynomial root solver is needed.
    for grid in (3, 5, 7):
        found = []
        for e in range(-r-3, r+4):
            k, step = max(0,grid-e), 1 << max(0,e-grid)
            lo = (1 << grid)*step
            v = ev(g,lo,k)
            for _ in range(1 << grid):
                hi = lo+step
                w = ev(g,hi,k)
                if v == 0:
                    found.append((lo,lo,k,0))
                elif w and (v>0)!=(w>0):
                    found.append((lo,hi,k,v>0))
                lo,v = hi,w
            if len(found)==len(g)-1:
                break
        if len(found)==len(g)-1:
            break
    assert len(found)==len(g)-1
    out = []
    for j,(a,b,k,positive) in enumerate(found[:d-1],1):
        for _ in range(108):
            if a==b:
                break
            mid = a+b
            k += 1
            v = ev(g,mid,k)
            if not v:
                a=b=mid
            elif (v>0)==positive:
                a,b = mid,b*2
            else:
                a,b = a*2,mid
        def weight(lower):
            return tuple(((-1)**(j+i)*(a if ((j+i)%2==0)==lower else b)**i)
                         << (k*(d-i)) for i in range(d+1))
        out.append((weight(True),weight(False),(a,b,k)))
    return out

def advance(state,b,width):
    D,A = state
    n = len(D)
    if not n:
        return [1]+[0]*(b-1),[0]*b
    tail,left = sum(D)+sum(A),0
    nd,na = [],[]
    for i in range(n+1):
        c = 1 if b==1 else comb(n+b-1-i,b-1)
        nd.append(tail if c==1 else c*tail)
        na.append((left if c==1 else c*left) << width)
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
        out.append(out[-1]+v)
    return out

def rankcheck(r, states, width):
    p,d = r+2,(r-1)//2
    W = separators(r)
    first = min(states)
    mask = (1<<width)-1
    def unpack(v):
        return [(v>>(width*i)) & mask for i in range(d+1)]
    maxima = unpack(prefixes(states[first])[-1])
    shifts = [max(0,c.bit_length()-26) for c in maxima]
    weights,errors = [],[]
    for lo,hi,iv in W:
        v = [w<<q for w,q in zip(lo,shifts)]
        cut = max(0,max(abs(w).bit_length() for w in v)-26)
        u = [w>>cut for w in v]
        weights.append(u)
        errors.append(sum(min(0,w) for w,q in zip(u,shifts) if q))
    U = np.array(weights,dtype=np.int64).T
    err = np.array(errors,dtype=np.int64)
    size = width//8
    stride = size*(d+1)+8
    off = np.array([i*size+q//8 for i,q in enumerate(shifts)])
    rem = np.array([q%8 for q in shifts],dtype=np.uint64)
    fallbacks = 0
    for h,state in states.items():
        row = prefixes(state)
        assert len(row)==p+1 and row[-1]>>(width*(d+1))==0
        assert row[0]&mask and row[0]>>(width*d)
        raw = b"".join(v.to_bytes(stride,"little") for v in row)
        windows = np.ndarray((p+1,stride-7),dtype="<u8",buffer=raw,strides=(stride,1))
        M = ((windows[:,off] >> rem) & ((1<<26)-1)).astype(np.int64)
        # Each product fits in 53 bits; the dot product fits in int64.
        # Flooring both mantissas gives a lower bound after err accounts
        # for the discarded part of a coefficient with negative weight.
        LB = M@U + err
        for t,j in zip(*np.nonzero(LB<=0)):
            t,j = int(t),int(j)
            fallbacks += 1
            c = unpack(row[t])
            lo,hi,iv = W[j]
            if sum(map(int.__mul__,c,lo))<=0:
                upper = sum(map(int.__mul__,c,hi))
                return (h,t,j+1,"wrong" if upper<0 else "unresolved",c,iv),fallbacks
    return None,fallbacks

def run(ds,end):
    k = len(ds)
    bound = (end+3)*factorial(end+2)*comb(end-1,k)
    width = 8*((bound.bit_length()+7)//8)
    base = ([],[])
    one,two = {},{}
    checks,fb,last = 0,0,32
    # Keep D,A for the entire simultaneous upper tail. At step s a
    # shape either ends in a singleton or has its final jump exactly at s.
    for s in range(1,end):
        if k==2:
            for i,prev in one.items():
                new = advance(prev,ds[1]+1,width)
                for j in range(i+1,s):
                    two[i,j] = merge(advance(two[i,j],1,width),new)
                two[i,s] = new
        new = advance(base,ds[0]+1,width)
        for i in range(1,s):
            one[i] = merge(advance(one[i],1,width),new)
        one[s] = new
        base = advance(base,1,width)
        r=s+1
        if r>=33:
            states = two if k==2 else one
            miss,f = rankcheck(r,states,width)
            fb += f
            if miss:
                print("STOP",ds,r,miss,flush=True)
                break
            checks += len(states)*(r+3)*((r-1)//2-1)
            last = r
            if r in (33,36,40,44,48,52,56,60,64,68,72,76):
                print("pass through",r,ds,"signs since rank 33",checks,
                      "full-integer fallbacks",fb,flush=True)
        if monotonic()-start>185:
            break
    print("completed",ds,"through",last,"signs",checks,"fallbacks",fb,flush=True)

run((3,),76)
if monotonic()-start<140:
    run((1,2),44)
```
