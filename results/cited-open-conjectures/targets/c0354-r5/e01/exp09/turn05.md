```python
from math import comb, prod
from fractions import Fraction
from itertools import accumulate
from functools import lru_cache

@lru_cache(maxsize=4096)
def A(t, k):
    out, edge = [1], 1
    for i in range(1, k+1):
        out.append(4*out[-1] + (t-1)*edge//i)
        edge = edge*(t+2*i)*(t+2*i-1)//(i*(t+i))
    return tuple(out)

@lru_cache(maxsize=8192)
def Lrow(n, r):
    return tuple(accumulate(comb(n,i) for i in range(r+1)))

@lru_cache(maxsize=64)
def exact_profiles(s,k,q):
    m = q+2*k
    out = []
    for d in range(s+1, 2*k-s):
        top = min(d,k)
        l = Lrow(m-d,min(k,m-d))
        tail = [0]*(top+2)
        for j in range(top,-1,-1):
            tail[j] = tail[j+1]+comb(d,j)*l[min(k-j,m-d)]
        assert tail[0] == A(q,k)[k]
        for a in range((d+s)//2+1,top+1):
            base = tail[0]+sum(comb(s,i)*tail[d-a+i] for i in range(1,s+1))
            out.append((base,tail[a],d,a))
    return out

def exact(p,q,s,k):
    gain = Lrow(p+s,s)[-1]-(1<<s)
    v,d,a = max((base+gain*h,d,a) for base,h,d,a in exact_profiles(s,k,q))
    f,e = divmod(s,2)
    x,y = A(p,k+f),A(q,k+f)
    b = max(x[i]*y[k+f-i] for i in range(k+f+1)) << e
    return v,b,d,a

# Print actual selector optima at the first inconclusive grid points from turn 4.
misses = (89,90,91,92,93,94,112,113)
for k in misses:
    q = 12 if k<=94 else 13
    v,b,d,a = exact(10,q,10,k)
    print("former inconclusive point: (p,q,s,k,d,a), exact size/B:",
          (10,q,10,k,d,a),Fraction(v,b),flush=True)

# Certify whole k-intervals, not just the first inconclusive p,q in each.
# As in turns 3-4, q>=2k is covered by moving 2*ceil(s/2) coordinates.
# For the rest, lo/K <= (q-1)/k <= hi/K, K<=k<=M.
def block(s,K,M):
    f,e = divmod(s,2)
    S,star = s+1,1<<s
    i = min(2*s+1,K+f)
    wide = A(2*K+1,K)
    T = s
    while True:
        # Delta^b L_{p+c}(r) = L_{p+c}(r-b), with negative radii zero.
        # Test all Newton coefficients of the product-minus-V tail.
        x,l = Lrow(T+2*i,i),Lrow(T+s,s)
        gap = [(x[i-b]<<e)*wide[K-i+f] - l[s-b]*wide[K] for b in range(s+1)]
        if gap[0]>0 and min(gap)>=0:
            break
        T *= 2

    @lru_cache(None)
    def bounds(lo):
        t = Fraction(K+lo,K)**S
        # First-hit reflection gives H <= L_m(k-S). Dividing by L_m(k)
        # gives at most C(m,k-S)/C(m,k), by comparing each layer ratio.
        # Each factor (k-u)/(k+q+1+u) increases with k at fixed (q-1)/k.
        reflected = Fraction(prod((M-u)*K for u in range(S)),
                             prod((K+lo)*M+(2+u)*K for u in range(S)))
        h = min(reflected,1/(1+t))
        # upper = max(star, intercept + h*V); opposite fibers cost star-1.
        intercept = star-h*(star+(star-1)*t)
        den = h.denominator*intercept.denominator
        return int(intercept*den),int(h*den),den

    @lru_cache(None)
    def xrow(p):
        return tuple(v<<e for v in A(p,K+f)[f:])

    todo = [(s,T-1,0,2*K)] if T>s else []
    boxes = sharp = 0
    while todo:
        pl,pu,lo,hi = todo.pop()
        b0,b1,den = bounds(lo)
        u = b0+b1*Lrow(pu+s,s)[-1]
        x = xrow(pl)
        assert x[0]>star
        y = A(hi+1,K)
        if u<=star*den or any(xx*y[K-j]*den > u*y[K] for j,xx in enumerate(x)):
            boxes += 1
            continue
        if pl<pu and (hi-lo<=1 or (pu-pl)*(K+lo)>=(hi-lo)*(pl+s)):
            mid=(pl+pu)//2
            todo.extend([(pl,mid,lo,hi),(mid+1,pu,lo,hi)])
        elif hi-lo>1:
            mid=(lo+hi)//2
            todo.extend([(pl,pu,lo,mid),(pl,pu,mid,hi)])
        elif K<M:
            return False,boxes,sharp
        elif lo<hi:
            todo.extend([(pl,pu,lo,lo),(pl,pu,hi,hi)])
        else:
            assert pl==pu and K==M
            v,b,d,a = exact(pl,1+lo,s,K)
            if v>=b:
                print("NON-STRICT", (pl,1+lo,s,K,d,a),v,b,flush=True)
                raise SystemExit
            sharp += 1
    return True,boxes,sharp

for k in misses:
    ok,boxes,sharp = block(10,k,k)
    assert ok
    print("s=10, all p,q,d,a certified at k =",k,"boxes/exact points",boxes,sharp,flush=True)

# Extend the all-p, all-q result for smaller k to all s, odd s first.
for s in (*range(11,64,2),*range(12,64,2)):
    lo,hi = max(25,s+1),64
    intervals = [(lo,hi)]
    accepted = boxes = sharp = covered = 0
    while intervals:
        K,M=intervals.pop()
        ok,b,h=block(s,K,M)
        if ok:
            accepted += 1
            boxes += b
            sharp += h
            covered += M-K+1
        else:
            assert K<M
            mid=(K+M)//2
            intervals.extend([(K,mid),(mid+1,M)])
    assert covered==hi-lo+1
    print("s, complete k interval, certified blocks/boxes/exact points:",
          s,(lo,hi),accepted,boxes,sharp,flush=True)
```
