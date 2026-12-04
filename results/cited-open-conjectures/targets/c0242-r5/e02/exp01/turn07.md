```python
from math import comb, gcd, isqrt
from itertools import product
from time import monotonic
from functools import lru_cache
import numpy as np

# At even child size, align the two ends about the CHILD center. The
# zeroth and second centered moments depend only on the pair sums S_j
# in {0,1,2}. This is a projection of the same four-column lattice test.
def prepare(n):
    assert not n % 2
    m = n//2
    V = []
    c = 1
    for j in range(m+1):
        v = -c if j&1 else c
        V.append((v,v*(n-2*j)**2))
        c = c*(n-j)//(j+1)
    # H[i] = (content, P,T,U, unscaled determinant); normalized
    # column basis (P,T), (0,U) for the weights i through m.
    H = [None]*(m+1)
    g,P,T,U = abs(V[m][0]),1,0,0
    H[m] = (g,P,T,U,0)
    for i in reversed(range(m)):
        x,y = V[i]
        ng = gcd(g,x)
        f = g//ng
        P,T,U = P*f,T*f,U*f
        x,y = x//ng,y//ng
        p = gcd(P,x)
        v = pow(x//p,-1,P//p) if p<P else 0
        u = (p-v*x)//P
        oldT = T
        T = u*T+v*y
        U = gcd(U,(P//p)*y-(x//p)*oldT)
        P,g = p,ng
        T %= U
        H[i] = (g,P,T,U,g*g*P*U)
    return V,H

@lru_cache(maxsize=8192)
def factors(x):
    out = []
    p = 2
    while p*p <= x:
        if not x%p:
            h = 1
            while not x%p:
                h *= p
                x //= p
            out.append((p,h))
        p += 1 if p==2 else 2
    if x>1:
        out.append((x,x))
    return out

def congruences(V,H,a,b):
    g = H[a][0]
    gb,P,T,U,_ = H[b]
    assert U and gb%g==0
    M = (gb//g)*P*U
    block = [(x//g,y//g) for x,y in V[a:b]]
    cand = []
    for residues in ([U*x%M for x,y in block],[(P*y-T*x)%M for x,y in block]):
        h = gcd(M,*residues)
        m = M//h
        if m==1:
            continue
        residues = [v//h for v in residues]
        for p,q in factors(m):
            cand.append((q,p,[v%q for v in residues]))
    # Use independent prime rows whose mixed-radix key fits in uint64.
    # Dropping rows can only turn an exclusion into an inconclusive match.
    used = {}; rows = []; size = 1
    for q,p,v in sorted(cand,key=lambda x:-x[0]):
        while q>1 and size*q >= 1<<62:
            q //= p
        if q==1:
            continue
        red = [x%p for x in v]
        pivs = used.setdefault(p,[])
        for k,r in pivs:
            f = red[k]
            if f:
                red = [(x-f*y)%p for x,y in zip(red,r)]
        if not any(red):
            continue
        k = next(i for i,x in enumerate(red) if x)
        f = pow(red[k],-1,p)
        pivs.append((k,[x*f%p for x in red]))
        rows.append((q,[x%q for x in v]))
        size *= q
    return rows

def ternary_keys(rows,a,b,first,negative):
    length = b-a
    count = (len(first)*3**(length-1)) if first is not None else 3**length
    K = np.zeros(count,dtype=np.uint64)
    buf = np.empty(count,dtype=np.int64)
    for q,v in rows:
        sg = -1 if negative else 1
        if first is None:
            buf[0] = 0
            filled,start = 1,a
        else:
            filled,start = len(first),a+1
            buf[:filled] = [(sg*e*v[a])%q for e in first]
        for x in v[start:b]:
            for e in (1,2):
                out = buf[e*filled:(e+1)*filled]
                np.add(buf[:filled],(sg*e*x)%q,out=out)
                np.subtract(out,q,out=out,where=out>=q)
            filled *= 3
        assert filled == count
        K *= np.uint64(q)
        K += buf.view(np.uint64)
    return K

def admits(V,H,a,b,first):
    rows = congruences(V,H,a,b)
    if not rows:
        return True
    length = b-a
    split = (length+1)//2
    right = ternary_keys(rows,split,length,None,True)
    right.sort()
    left = ternary_keys(rows,0,split,first,False)
    for j in range(0,len(left),65536):
        s = left[j:j+65536]
        ix = np.searchsorted(right,s)
        ix = np.minimum(ix,len(right)-1)
        if np.any(right[ix]==s):
            return True
    return False

checks = matches = 0
for n in (16,26,40,58):
    V,H = prepare(n)
    for a in range(n//2-6):
        b = a+5
        g,P,T,U,_ = H[b]
        for first in ((1,2),(2,)):
            truth = False
            for z in product(first,*([(0,1,2)]*(b-a-1))):
                x = sum(k*v[0] for k,v in zip(z,V[a:b]))
                y = sum(k*v[1] for k,v in zip(z,V[a:b]))
                if x%(g*P)==0 and (y-(x//(g*P))*g*T)%(g*U)==0:
                    truth = True
                    break
            got = admits(V,H,a,b,first)
            assert got or not truth,(n,a,first)
            checks += 1
            matches += truth
print("ternary_projection_oracle_checks",checks,"true_local_matches",matches,flush=True)

# Parent first-pair cutoffs from turn 5, less 3 and 4 exhausted in turn 6.
intervals = [(5,5),(47,50),(156,156),(201,210),(377,380),(405,414),(801,804),
             (911,920),(1044,1044),(1091,1094),(1247,1256),(1433,1436),
             (1673,1682),(1746,1746),(1773,1776),(1997,2000),(2213,2220),
             (2415,2424),(2571,2582),(2637,2642),(2723,2729),(3047,3054)]
A = {j for lo,hi in intervals for j in range(lo,hi+1)}
assert len(A)==133
# Both child endpoints are zero, so reflection preserves normalization.
# Orient a first nonzero child pair at r to put a 1 at n-r. Its parent
# first pair is r-1. If S_r=1, reflecting it gives parent first pair r.
n = 8194
V,H = prepare(n)
pending = {a+1:((1,2) if a+1 in A else (2,)) for a in A}
assert max(pending)<n//2
tic = monotonic()
deadline = tic+239
for W in (12,17,21,24,26,28,30):
    before = len(pending)
    total = 0
    done = True
    for a in sorted(list(pending),reverse=True):
        if monotonic()>deadline:
            done = False
            break
        first = pending[a]
        options = []
        for b in range(a+1,a+W+1):
            det = H[b][-1]
            if det == H[b-1][-1]:
                continue
            index = det//H[a][-1]
            assert det%H[a][-1]==0
            costbits = ((3**(b-a-1))*len(first)).bit_length()
            options.append((min(index.bit_length(),62)-costbits,b))
        for _,b in sorted(options,reverse=True)[:3]:
            total += 1
            if not admits(V,H,a,b,first):
                del pending[a]
                break
    print("child_n",n,"block_limit",W,"completed_pass",done,"queries",total,
          "newly_exhausted_child_roots",before-len(pending),
          "unresolved_child_first_pairs",len(pending),
          "deepest",max(pending,default=-1),"seconds",round(monotonic()-tic,2),flush=True)
    if not pending or not done or monotonic()>deadline:
        break
print("remaining_child_pair_positions",sorted(pending),flush=True)
```
