```python
from collections import Counter
from functools import lru_cache
from math import factorial, prod
from time import monotonic

start = monotonic()

@lru_cache(None)
def parts(n, hi, length):
    if n == 0:
        return ((),)
    if length == 0 or hi * length < n:
        return ()
    return tuple((a,) + p
                 for a in range(min(hi, n), (n-1)//length, -1)
                 for p in parts(n-a, a, length-1))

def N(v):
    return sum(i*a for i,a in enumerate(v))

def deficits(v, w):
    s = 0
    out = []
    for a,b in zip(v,w):
        s += a-b
        out.append(s)
    return out

def pad(v, L):
    return v + (0,)*(L-len(v))

def hs(v,d):
    return [d*(1+sum(b >= j for b in v[i+1:]))-(a-j)
            for i,a in enumerate(v) for j in range(1,a+1)]

def digitlist(y,B):
    Q = 1 << B
    mask = Q-1
    ans = []
    while y:
        a = y & mask
        if a >= Q//2:
            a -= Q
        ans.append(a)
        y = (y-a) >> B
    return ans

def matrix_terms(w, x, d):
    # Coefficient of s_w in t^(1-L) D_L s_x.
    # Clearing the Vandermonde, branch s_x(qX_i,X_hat_i) over k interlacing x.
    # The other L-1 variables have alternant index
    # theta = (w_0+1,...,w_(i-1)+1,w_(i+1),...,w_(L-1)).
    # Vertical Pieri independently permits k_j=theta_j or theta_j-1.
    # Emit (sign, power, f) for sign*q^power*(1-q^(d+1))^f.
    L = len(w)
    radix = L+1
    left = [0]
    for j in range(L-1):
        a,b = x[j+1],x[j]
        h = w[j]+1
        keep = a <= h <= b
        drop = a <= h-1 <= b
        if not (keep or drop):
            break
        left.append(left[-1]+(1 if keep and drop else radix if drop else 0))
    right = 0
    for i in range(L-1,-1,-1):
        if i < len(left):
            forced,free = divmod(left[i]+right,radix)
            e = w[i]-i+(d+1)*forced
            assert e >= 0
            yield (-1 if (i+forced)%2 else 1), e, free
        if i:
            a,b = x[i],x[i-1]
            h = w[i]
            keep = a <= h <= b
            drop = a <= h-1 <= b
            if not (keep or drop):
                break
            right += 1 if keep and drop else radix if drop else 0

def run(v,d,L,benchmark=None,deadline=None):
    n,m = sum(v),len(v)
    vp = pad(v,L)
    # Exact balanced Kronecker decoding: (13) bounds each monomial by the
    # number of fillings times the l1 norms of its n normalized factors;
    # Schur extraction via the alternant adds at most L! such terms.
    bound = factorial(L)*min(factorial(n),L**n)*d**m*max(d*m,v[0])**(n-m)
    B = bound.bit_length()+2
    Q = 1 << B
    shift = d*(n+N(v))
    hook = hs(v,d)
    assert min(hook)>0
    diag = (1 << (B*(shift-sum(hook)))) * prod((Q**h-1)//(Q-1) for h in hook)
    W = [pad(w,L) for w in parts(n,v[0],L)
         if min(deficits(vp,pad(w,L)))>=0]
    W.sort(reverse=True)
    assert W[0]==vp
    val, eig, done = [], lambda x:sum(1 << (B*(a+d*i)) for i,a in enumerate(x)), []
    E = eig(vp)
    counts,distances = Counter(),Counter()
    best = None
    checkval = None
    for row,w in enumerate(W):
        if deadline is not None and row%8==0 and monotonic()>deadline:
            return None
        if row==0:
            s = diag
        else:
            den = E-eig(w)
            assert den != 0
            rhs = 0
            sw = tuple(__import__('itertools').accumulate(w))
            for (x,sx),vals in zip(done,val):
                # If x does not dominate w then its Schur matrix entry is zero.
                if x[0]<w[0] or x[-1]>w[-1] or any(a<b for a,b in zip(sx,sw)):
                    continue
                for sign,e,f in matrix_terms(w,x,d):
                    add = vals[f] << (B*e)
                    rhs = rhs+add if sign>0 else rhs-add
            low = (den & -den).bit_length()-1
            assert (rhs>>low)<<low == rhs
            s,rem = divmod(rhs>>low,den>>low)
            assert rem==0,(v,w,d)
        if benchmark and w==pad(benchmark,L):
            checkval = (Q,B,shift,s)
        a = [s]
        for j in range(L-1):
            a.append(a[-1]-(a[-1] << (B*(d+1))))
        val.append(a)
        done.append((w,tuple(__import__('itertools').accumulate(w))))
        ell = sum(t>0 for t in w)
        if ell<=m or min(deficits(vp,w)[:ell-1])<=0:
            continue
        c = digitlist(s,B)
        if c and min(c)<0:
            j = next(i for i,t in enumerate(c) if t<0)
            print("CANDIDATE for independent generic verification",
                  v,w[:ell],d,j-shift,c[j],flush=True)
            raise SystemExit
        counts["strict"] += 1
        counts["zero"] += not c
        counts["length_at_least_7"] += ell>=7
        dist = N(w)-N(v)
        distances[dist] += 1
        if c and (best is None or dist>best[0]):
            lo = next(i for i,t in enumerate(c) if t)
            best = (dist,w[:ell],lo-shift,len(c)-1-shift,c[lo],c[-1],sum(c))
    return counts,distances,best,len(W),checkval

for d in (2,3,4):
    *_,chk = run((3,1),d,2,(2,2))
    Q,B,H,s = chk
    br = lambda j:(Q**j-1)//(Q-1)
    assert s == Q**(H+2-5*d)*br(d)**2*br(d+1)*br(2*d-2)
v,w = (6,5,4,3,2,1,1,1),(5,5,4,3,2,2,1,1)
*_,chk = run(v,1,8,w)
Q,B,H,s = chk
assert s == (Q**(H-40)*(1+Q)**3*(1+Q+Q*Q)**6*
             sum(a*Q**i for i,a in enumerate((1,15,65,106,65,15,1))))
print("Direct Schur recurrence agrees with (33) and the n=23 reference coordinate.",flush=True)

# Complete strict cones, not draws of individual lambda: one deterministic
# representative per (n,d), all strict targets of length at most L.
# Require an actual gap d so the d>1 cones need not come from d=1 inputs.
total,ds = Counter(),Counter()
totstates = 0
globalbest = None
completed = []
for n in (23,30,24,29,25,28,26,27):
    for d in (1,2,3,4):
        m,L = {1:(8,10),2:(6,8),3:(6,8),4:(6,8)}[d]
        pool = [v for v in parts(n,n,m) if len(v)==m and v[0]>=5 and
                max(a-b for a,b in zip(v,v[1:]+(0,)))==d]
        if not pool:
            continue
        pool.sort(key=lambda v:(N(v),v))
        v = pool[len(pool)//2]
        ans = run(v,d,L,deadline=start+274)
        if ans is None:
            print("time limit; last incomplete cone excluded",n,d,flush=True)
            break
        counts,distances,best,states,_ = ans
        completed.append((n,d))
        total.update(counts)
        ds.update(distances)
        totstates += states
        if best and (globalbest is None or best[0]>globalbest[0]):
            globalbest = (best[0],v,d,best[1:])
        print("cone",v,"d",d,"L",L,"states",states,"strict",counts["strict"],
              "zeros",counts["zero"],"distance range",(min(distances),max(distances))
              if distances else None,flush=True)
    else:
        continue
    break
print("complete cones",len(completed),"states",totstates,"counts",dict(total))
print("counts by dominance distance",sorted(ds.items()))
print("deepest (distance,nu,d,(lambda,minpow,maxpow,first,last,value-at-1)):",globalbest)
print("seconds",round(monotonic()-start,1))
```
