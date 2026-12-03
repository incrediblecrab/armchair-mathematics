```python
from math import gcd, isqrt
from functools import lru_cache
from itertools import product
from time import monotonic

# Use even counts k=2p. Pick a longest row f: L_f>n/3, so its
# horizontal step has gcd at most 2 with n. If k_f(L_f-k_f)>=n,
# this row covers its entire step subgroup. In every other active
# row insist k<L, so an even index sum is available. All starts then
# cancel modulo 2. This suffices for arbitrary legal strides.
@lru_cache(maxsize=180000)
def qmask(m, L, f, eps):
    n = 6*m
    a = [0]*6
    b = [max(0,(l-1)//2) for l in L]
    l = L[f]
    if l*l < 4*n:
        return 0
    v = (l-isqrt(l*l-4*n)+1)//2
    a[f] = (v+1)//2
    b[f] = (l-v)//2
    if a[f] > b[f]:
        return 0
    assert (2*a[f])*(l-2*a[f]) >= n
    low = [a[i]+a[i+3] for i in range(3)]
    high = [b[i]+b[i+3] for i in range(3)]
    if not sum(low) <= 3*m <= sum(high):
        return 0
    mask = 0
    for q in range(6):   # j=2q
        # P_d=sum of the two p's at order n/d. P2+2P3=q*m.
        s = (3-q)*m
        t = q*m
        zmin = max(low[2],low[0]-s,(t-high[1]+1)//2)
        zmax = min(high[2],high[0]-s,(t-low[1])//2)
        for z in range(zmin,zmax+1):
            p1,p2 = s+z,t-2*z
            x0,x1 = max(a[3],p1-b[0]),min(b[3],p1-a[0])
            y0,y1 = max(a[4],p2-b[1]),min(b[4],p2-a[1])
            # B(p) mod 3 equals p_{u,1}-p_{u,2}.
            lo,hi = x0-y1,x1-y0
            if lo + (-eps*q-lo)%3 <= hi:
                mask |= 1<<q
                break
    return mask

def cover(P, threshold, f, step, residues, seconds):
    # For an infinite cover p_i=floor(P*L_i/n); sum p_i>=2P-5.
    # Check every grid box, including boxes containing empty rows.
    # For a finite cover P=n and p_i=L_i exactly.
    start = monotonic()
    cap = (4*P//5,P//2,P//3)*2
    low = [0]*6
    low[f] = P//3 + (not step)
    stack = [(tuple(low),cap)]
    nodes = leaves = 0
    while stack:
        A,Z = stack.pop()
        Z = tuple(min(v,Z[f]) for v in Z)
        if sum(Z)<threshold:
            continue
        A = [max(v,threshold-sum(Z)+z) for v,z in zip(A,Z)]
        A[f] = max(A)
        if any(a>z for a,z in zip(A,Z)):
            continue
        A = tuple(A)
        nodes += 1
        if nodes%512 == 0 and monotonic()-start > seconds:
            return ("timeout",nodes,leaves,len(stack))
        def lens(m):
            return tuple(6*m*x//P for x in A)
        # Write m=r+h*step. Combine an r-profile and h copies of a
        # step-profile at the SAME q. Require B(p_step)=0 mod 3 so
        # adding it does not change the required B(p_r) residue.
        slopes = qmask(step,lens(step),f,0) if step else 63
        fail = None
        for r,eps in residues:
            if not slopes & qmask(r,lens(r),f,eps):
                fail = (r,eps)
                break
        if fail is None:
            leaves += 1
            continue
        if sum(A)>=threshold:
            return ("insufficient criterion",nodes,leaves,A,fail,slopes)
        i = max(range(6),key=lambda j:Z[j]-A[j])
        mid = (A[i]+Z[i])//2
        assert A[i]<=mid<Z[i]
        stack.append((A,Z[:i]+(mid,)+Z[i+1:]))
        stack.append((A[:i]+(mid+1,)+A[i+1:],Z))
    return ("complete",nodes,leaves)

def signs(m):
    return [e for e in (-1,1) if gcd(1+e*m,6)==1]

for m in range(2,24,2):
    n = 6*m
    results = [cover(n,2*n+1,f,0,[(m,e) for e in signs(m)],4)
               for f in (0,1,3,4)]
    print("finite",n,results,flush=True)

# floor bounds add superadditively; positive k is strictly below the
# combined length. The combined focal width is at least the sum of
# component widths, hence >=6m. step is a multiple of 6 to preserve
# which u signs are legal. Each completed cover proves its entire tail.
P,step = 120,24
residues = [(r,e) for r in range(24,48,2) for e in signs(r)]
for f in (0,1,3,4):
    print("all even m>=24, focus",f,cover(P,2*P-5,f,step,residues,38),
          flush=True)
print("profile-cache",qmask.cache_info())
```
