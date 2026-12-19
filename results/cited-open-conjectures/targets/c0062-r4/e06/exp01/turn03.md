```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb, factorial, prod
from time import monotonic

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((j,) + p for j in range(1, min(n, cap) + 1)
                 for p in parts(n-j, j))

@cache
def conj(p):
    return tuple(sum(x >= j for x in p) for j in range(1, max(p, default=0)+1))

def gaps(l, m):
    return tuple(x-y for x, y in zip(accumulate(l+(0,)*len(m)), accumulate(m)))

def add(p, q):
    r = list(p) + [0]*max(0, len(q)-len(p))
    for i, c in enumerate(q):
        r[i] += c
    return tuple(r)

def mul(p, q):
    r = [0]*(len(p)+len(q)-1)
    for i, c in enumerate(p):
        for j, v in enumerate(q):
            r[i+j] += c*v
    return tuple(r)

@cache
def gauss(n, r):
    assert 0 <= r <= n
    return (1,) if r in (0, n) else add(gauss(n-1, r), (0,)*(n-r)+gauss(n-1, r-1))

@cache
def vertical(p, r):
    ans = []
    for h in parts(sum(p)+r, sum(p)+r):
        m = max(len(p), len(h))
        if not all(x-y in (0, 1) for x, y in zip(h+(0,)*(m-len(h)), p+(0,)*(m-len(p)))):
            continue
        v, hp, pp = (1,), conj(h)+(0,), conj(p)+(0,)*m
        for i in range(len(hp)-1):
            v = mul(v, gauss(hp[i]-hp[i+1], hp[i]-(pp[i] if i<len(pp) else 0)))
        ans.append((h, v))
    return ans

@cache
def elementary(cols):
    if not cols:
        return {():(1,)}
    ans = {}
    for p, w in elementary(cols[:-1]).items():
        for h, v in vertical(p, cols[-1]):
            ans[h] = add(ans.get(h, ()), mul(w, v))
    return ans

@cache
def masks(s, r):
    if not r:
        return (0,)
    if r == s.bit_count():
        return (s,)
    b = s & -s
    return masks(s-b, r) + tuple(b+t for t in masks(s-b, r-1))

def evaluate(p, base):
    a = 0
    for v in reversed(p):
        a = a*base+v
    return a

def digits(x, w):
    half = 1 << (w-1)
    while x:
        v = ((x+half) & (2*half-1))-half
        yield v
        x = (x-v) >> w

def hhl(lam, targets, width):
    n = sum(lam)
    cells = [(i,j) for i in reversed(range(len(lam))) for j in range(lam[i])]
    att = [sum(1 << v for v,(r,c) in enumerate(cells)
               if (r==i and c>j) or (r==i-1 and j>c)) for i,j in cells]
    up = [(1 << cells.index((i+1,j))) if (i+1,j) in cells else 0 for i,j in cells]
    arm = [lam[i]-j-1 for i,j in cells]
    leg1 = [sum(z>j for z in lam[i:]) for i,j in cells]
    size = 1 << n
    U, A, L, interior = ([0]*size for _ in range(4))
    for s in range(1,size):
        bit = s & -s
        i, z = bit.bit_length()-1, s-bit
        U[s], A[s], L[s] = U[z] | up[i], A[z]+arm[i], L[z]+leg1[i]
        interior[s] = interior[z]+(att[i]&z).bit_count()
    off = sum(comb(a,2) for a in lam[1:])
    aq = sum(comb(a,2) for a in lam)
    stride = 1+sum(i*a for i,a in enumerate(lam))
    w = factorial(n).bit_length()+1
    mask = (1<<w)-1

    @cache
    def fill(s, alpha):
        if len(alpha)==1:
            return 1 << (w*stride*interior[s])
        total = 0
        for t in masks(s,alpha[0]):
            rest = s^t
            desc = U[t]&rest
            bits, cnt = t, 0
            while bits:
                bit = bits & -bits
                cnt += (att[bit.bit_length()-1]&s).bit_count()
                bits -= bit
            exponent = (cnt+A[desc])*stride+L[desc]
            total += fill(rest,alpha[1:]) << (w*exponent)
        return total

    answer = {}
    for nu in targets:
        alpha = conj(nu)
        raw = fill(size-1,alpha)
        shift = w*off*stride
        assert raw == (raw >> shift) << shift
        raw >>= shift
        row, check = [], 0
        for a in range(aq+1):
            tpoly = []
            for b in range(stride):
                v = raw & mask
                raw >>= w
                tpoly.append(v)
                check += v
            row.append(evaluate(tpoly,1<<width))
        assert not raw and check == factorial(n)//prod(factorial(i) for i in alpha)
        answer[nu] = row
    fill.cache_clear()
    return answer

def prepare(l, m, terms, full):
    lo = min(a for a,b,c in terms)
    bot = min(b for a,b,c in terms)
    rows = {}
    for a,b,c in terms:
        p = rows.setdefault(a-lo, [])
        b -= bot
        p.extend([0]*max(0,b+1-len(p)))
        p[b] = c
    h = sum(l)-len(m)
    if full:
        for mult in Counter(m).values():
            for j in range(2,mult+1):
                for a,p in rows.items():
                    r = list(accumulate(p+[0]*(j-1)))
                    rows[a] = [v-(r[i-j] if i>=j else 0) for i,v in enumerate(r)]
    while h and all(sum(p)==0 for p in rows.values()):
        rows = {a:list(accumulate(p))[:-1] for a,p in rows.items()}
        h -= 1
    J = [(a,b,c) for a,p in rows.items() for b,c in enumerate(p) if c]
    return J,h,lo,bot

def specialize(J,h,k,limit):
    r = [0]*(limit+1)
    for a,b,c in J:
        r[a*k+b] += c
    for _ in range(h):
        r = list(accumulate(r))
        assert r[-1]==0, ("inexact division",k,h)
    return r

def newton1(row):
    while row:
        if row[0]<0:
            return False
        row = [y-x for x,y in zip(row,row[1:])]
    return True

def newton2(grid):
    while grid:
        if not newton1(grid[0]):
            return False
        grid = [[y-x for x,y in zip(u,v)] for u,v in zip(grid,grid[1:])]
    return True

def certify(J,h,lo,bot,extra):
    stats = Counter()
    if h==0:
        if all(c>=0 for a,b,c in J):
            stats["positive_bivariate"] = 1
            return None,stats
        dct = Counter()
        for a,b,c in J:
            dct[a,b] += c
            dct[a,b+1] -= c
        J,h = [(a,b,c) for (a,b),c in dct.items() if c],1
    A, B = max(a for a,b,c in J), max(b for a,b,c in J)
    K = B+1+extra*h
    T = []
    for k in range(1,K+h):
        r = specialize(J,h,k,max(A*k+B,(A+1)*k-1) if k>=K else A*k+B)
        if min(r)<0:
            d = next(i for i,v in enumerate(r) if v<0)
            return ("negative",k,lo*k+bot+d,r[d]),stats
        if k<K:
            stats["small_k_degree_entries"] += len(r)
        else:
            T.append(r)
    for a in range(A+1):
        for b in range(K-1):
            if not newton1([r[a*(K+i)+b] for i,r in enumerate(T)]):
                k = K+h+3
                return ("mixed line",a,b,k,a*k+b+lo*k+bot),stats
            stats["lines"] += 1
        grid = [[T[x+y][a*(K+x+y)+K-1+x] for y in range(h-x)] for x in range(h)]
        if not newton2(grid):
            x,y = h+1,h+2
            k = K+x+y
            return ("mixed gap",a,k,a*k+K-1+x+lo*k+bot),stats
        stats["gaps"] += 1
    return None,stats

def coeff_at(prep,k,d):
    J,h,lo,bot = prep
    z = d-lo*k-bot
    if not h:
        return sum(c for a,b,c in J if a*k+b==z)
    return sum(c*comb(z-a*k-b+h-1,h-1) for a,b,c in J if a*k+b<=z)

def run(n):
    ps = sorted(parts(n,n))
    E = {v:elementary(conj(v)) for v in ps}
    bound = {}
    for v in ps:
        assert E[v][v] == (1,)
        bound[v] = factorial(n)//prod(factorial(i) for i in conj(v))
        for u,w in E[v].items():
            if u!=v:
                assert min(gaps(v,u))>=0
                bound[v] += sum(w)*bound[u]
    width = max(v.bit_length() for v in bound.values())+n+2
    B = 1 << width
    packed = {v:[(u,evaluate(p,B)) for u,p in E[v].items() if u!=v] for v in ps}
    bmu = {v:prod(1-B**j for i in set(v) for j in range(1,v.count(i)+1)) for v in ps}
    totals, failures = Counter(), []
    for l in ps:
        targets = [v for v in ps if min(gaps(l,v))>=0]
        M = hhl(l,targets,width)
        C = {}
        for v in targets:
            row = M[v]
            for u,e in packed[v]:
                for a,c in enumerate(C[u]):
                    row[a] -= e*c
            C[v] = row
            if len(v)==n:
                a = sum(comb(i,2) for i in l)
                assert all(x==int(i==a) for i,x in enumerate(row))
            if l==v:
                ref = [1]
                for i,z in enumerate(l):
                    for j in range(z):
                        a,b = z-1-j, sum(y>j for y in l[i:])
                        rr = ref+[0]*a
                        for h,c in enumerate(ref):
                            rr[h+a] -= B**b*c
                        ref = rr
                assert ref==[x*bmu[v] for x in row]
            if not (len(l)<len(v) and all(x>0 for x in gaps(l,v)[:-1])):
                continue
            terms = [(a,b,c) for a,x in enumerate(row) for b,c in enumerate(digits(x,width)) if c]
            totals["cores"] += 1
            for full,extra in ((False,0),(True,0),(True,2)):
                prep = prepare(l,v,terms,full)
                failure,stats = certify(*prep,extra)
                if failure is None:
                    totals.update(stats)
                    totals["needed_full_factor"] += int(full)
                    totals["needed_larger_threshold"] += int(extra!=0)
                    break
                if full and failure[0]=="negative":
                    break
            if failure:
                k,d = failure[1:3] if failure[0]=="negative" else failure[-2:]
                exact = coeff_at(prepare(l,v,terms,True),k,d)
                failures.append((l,v,failure,exact))
                if exact<0:
                    print("CANDIDATE",l,v,k,d,exact,flush=True)
                    return totals,failures
            if (l,v) in [((4,3,2,1),(2,2,2,2,1,1)),((5,3,2,1),(3,2,2,2,1,1)),
                          ((5,4,2,1),(3,3,2,2,1,1))]:
                J,h,lo,bot = prepare(l,v,terms,True)
                k=17
                r=specialize(J,h,k,max(a*k+b for a,b,c in J))
                supp=[i for i,c in enumerate(r) if c]
                i,j=supp[0],supp[-1]
                print("full witness",l,v,k,"support endpoints",i+lo*k+bot,j+lo*k+bot,
                      "internal zeros",j-i+1-len(supp),"first/last",r[i:i+3],r[j-2:j+1],
                      "peak",max(r),flush=True)
    return totals,failures

start = monotonic()
for n in range(2,13):
    totals,failures=run(n)
    print("degree",n,dict(totals),"unresolved",len(failures),failures[:3],
          "seconds",round(monotonic()-start,2),flush=True)
    if any(f[-1]<0 for f in failures):
        break
```
