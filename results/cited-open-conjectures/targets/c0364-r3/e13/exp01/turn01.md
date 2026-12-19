```python
from itertools import combinations_with_replacement
from functools import lru_cache
from collections import Counter
import time

# Search in increasing minimum outer size. A skew shape needs only its nonempty
# row widths w and the offsets d between successive rows, capped at the lower
# row width. Removing empty rows/columns preserves the row-count inequalities
# at every rational scale, not just the number of integral tableaux.
def partitions(n, top, rows):
    if n == 0:
        yield ()
    elif rows:
        for a in range(min(n, top), (n + rows - 1)//rows - 1, -1):
            for b in partitions(n-a, a, rows-1):
                yield (a,) + b

def inners(nu):
    a = [0]*len(nu)
    def rec(i):
        if i < 0:
            yield tuple(a)
        else:
            for a[i] in range(a[i+1], min(nu[i]-1, nu[i+1])+1):
                yield from rec(i-1)
    yield from rec(len(a)-2)

# A row is chosen from the largest letter down. If 'left' cells remain at
# letter k, they all contain letters <=k; strict columns bound this number by
# d + (# letters <k in the preceding row). The ballot condition bounds the
# number of copies of k by the surplus of k-1 before the row starts.
def transitions(i, width, offset, used, prev, target):
    m = len(used)
    K = min(i+1, m)
    cap = [width if k == 0 else used[k-1]-used[k] for k in range(K)]
    if target is not None:
        cap = [min(v, target[k]-used[k]) for k,v in enumerate(cap)]
    prefixcap = [0]
    col = [offset]
    for k in range(K):
        prefixcap.append(prefixcap[-1] + cap[k])
        col.append(col[-1] + prev[k])
    if prefixcap[-1] < width:
        return
    row = [0]*m
    def fill(k, left):
        if k < 0:
            yield tuple(row)
            return
        if left > col[k]:
            return
        lo = max(0, left-prefixcap[k])
        if k:
            lo = max(lo, left-col[k-1])
        for z in range(lo, min(left, cap[k])+1):
            row[k] = z
            yield from fill(k-1, left-z)
    yield from fill(K-1, width)

def base_fibers(w,d):
    m = len(w)
    zero = (0,)*m
    fibers = {}
    def rec(i, used, prev, path):
        if i == m:
            bucket = fibers.setdefault(used, [])
            if len(bucket) < 4:
                bucket.append(path)
            return
        for row in transitions(i,w[i],d[i],used,prev,None):
            rec(i+1,tuple(a+b for a,b in zip(used,row)),row,path+(row,))
    rec(0,zero,zero,())
    return fibers

def scaled_count(w,d,mu,M,cap):
    m = len(mu)
    target = tuple(M*v for v in mu)
    @lru_cache(None)
    def rec(i,used,prev):
        if i == len(w):
            return int(used == target)
        ans = 0
        for row in transitions(i,M*w[i],M*d[i],used,prev,target):
            ans += rec(i+1,tuple(a+b for a,b in zip(used,row)),row)
            if ans >= cap:
                return cap
        return ans
    zero = (0,)*m
    ans = rec(0,zero,zero)
    rec.cache_clear()
    return ans

def threefold_sums(bucket):
    flat = [sum(t,()) for t in bucket]
    return {tuple(a+b+c for a,b,c in zip(x,y,z))
            for x,y,z in combinations_with_replacement(flat,3)}

# An integral point of 3P that is a sum of three integral base hives cannot
# yield a denominator-three vertex: a mixed sum is a nontrivial barycenter.
# Constant sums give integral points of P. Thus equality of counts below is
# an exact exclusion, requiring no numerical rank tolerance. Fibers with four
# witnesses are excluded from the stronger claim regardless of their vertices.
# For base 1 and 2, the proved Fulton and Ikenmeyer laws give respectively
# 1 and 4 points at stretch three, all accounted for by these same sums.
def run():
    start = time.monotonic()
    totals = Counter()
    for N in range(1,36):
        s = Counter()
        for nu in partitions(N,N,8):
            for lam in inners(nu):
                if time.monotonic()-start > 215:
                    print("Last fully completed minimum outer size:",N-1)
                    print("Completed-size totals:",dict(totals))
                    print("Partial size",N,dict(s))
                    return
                w = tuple(b-a for a,b in zip(lam,nu))
                d = (w[0],)+tuple(lam[i-1]-lam[i] for i in range(1,len(w)))
                s["shapes"] += 1
                for mu,bucket in base_fibers(w,d).items():
                    c = len(bucket)
                    s["base_"+("4plus" if c==4 else str(c))] += 1
                    if c != 3:
                        continue
                    k = len(threefold_sums(bucket))
                    assert k in (7,10)
                    C3 = scaled_count(w,d,mu,3,k+1)
                    assert C3 >= k, (lam,mu,nu,k,C3)
                    if C3 != k:
                        print("SURVIVOR FOR VERTEX TEST, NOT A COUNTEREXAMPLE")
                        print("lambda,mu,nu =",lam,mu,nu)
                        print("exhaustive base tableaux (row-count vectors):",bucket)
                        print("distinct threefold sums:",k,"C(3) at least:",C3)
                        print("C(2):",scaled_count(w,d,mu,2,10**20))
                        return
                    s["C3_"+str(k)] += 1
                    if len(nu)==8:
                        s["eight_nonempty_rows_base3"] += 1
        totals.update(s)
        print(N,dict(s),flush=True)
    print("Completed-size totals:",dict(totals))

run()
```
