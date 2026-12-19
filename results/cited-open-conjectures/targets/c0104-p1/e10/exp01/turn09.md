```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, factorial, prod
from time import monotonic

# A negative two-level coordinate in the rising basis need not remain
# negative in the Newton basis appropriate to the final active columns:
# f_p(u) = sum_q binom(p,q) binom(u-1,q), for u >= 1.
# Test the entire exterior coordinate AFTER this Pascal multiplication.
# The nonsingleton-prefix cases left at four marks reduce to (2,1),
# (3,1), (2,2), and (2,1,1) after stripping any smaller singleton.
def det(rows):
    a = [list(row) for row in rows]
    if not a:
        return 1
    prev = sign = 1
    for i in range(len(a)-1):
        k = next((k for k in range(i,len(a)) if a[k][i]), None)
        if k is None:
            return 0
        if i != k:
            a[i],a[k] = a[k],a[i]
            sign = -sign
        v = a[i][i]
        for k in range(i+1,len(a)):
            w = a[k][i]
            for j in range(i+1,len(a)):
                a[k][j] = (v*a[k][j]-w*a[i][j])//prev
        prev = v
    return sign*a[-1][-1]

@cache
def column(P, levels, u):
    # All arguments are relative to the smallest displayed threshold.
    # Mask specifies the distinct levels used in this single column.
    cols = []
    for mask in range(1 << len(levels)):
        d = {0:1}
        for a in reversed(range(len(levels))):
            if not (mask >> a & 1):
                continue
            h = levels[a]
            if u <= h:
                d = {}
                break
            nxt = defaultdict(int)
            for k,c in d.items():
                nxt[k+1] += (u-h+k)*c
                nxt[k] -= k*c
            d = nxt
        cols.append(tuple(sum(c*comb(u+k+p-1,p) for k,c in d.items()) for p in P))
    return tuple(zip(*cols))

def test_block(P, levels, frozen, patterns):
    r = len(P)
    active = r-len(frozen)
    top = P[-1]+len(levels)
    # Forward differences at u=G+1 are exact Newton coordinates, since
    # each input polynomial has degree <= p+number of selected levels.
    work = [column(P,levels,levels[-1]+1+j) for j in range(top+1)]
    newton = []
    while work:
        newton.append(work[0])
        work = [tuple(tuple(y-x for x,y in zip(a,b)) for a,b in zip(A,B))
                for A,B in zip(work,work[1:])]
    cols = [column(P,levels,u) for u in frozen]+newton
    # Pack the level variables in a mixed radix: each determinant has
    # degree <= r separately in each. The l1 bound ensures signed digits
    # cannot be mistaken for carries from neighboring monomials.
    unit = [(r+1)**i for i in range(len(levels))]
    places = [sum(v for i,v in enumerate(unit) if mask>>i&1)
              for mask in range(1<<len(levels))]
    bound = factorial(r)*prod(max(sum(map(abs,col[i])) for col in cols) for i in range(r))
    width = max(3,bound.bit_length()+2)
    B = 1<<width
    packed = [[sum(c<<(width*e) for c,e in zip(row,places)) for row in col] for col in cols]
    targets = {m:width*sum(v*n for v,n in zip(unit,m)) for m in patterns}
    out = {m:{} for m in patterns}
    for Q in combinations(range(top+1),active):
        mat = packed[:len(frozen)]+[packed[len(frozen)+q] for q in Q]
        v = det(mat)  # transposed, with identical determinant
        for m,shift in targets.items():
            n = (v+((1<<shift)>>1))>>shift
            c = (n+B//2)%B-B//2
            out[m][Q] = c
    return out

def group(J,H):
    r = len(J)
    paths = {(0,)*r:1}
    for h in sorted(set(H),reverse=True):
        dst = defaultdict(int)
        for A in combinations([i for i,j in enumerate(J) if j>h],H.count(h)):
            for k,c in paths.items():
                for bits in range(1<<len(A)):
                    n = list(k)
                    w = c
                    for a,i in enumerate(A):
                        if bits>>a&1:
                            w *= J[i]-h+k[i]
                            n[i] += 1
                        else:
                            w *= -k[i]
                    if w:
                        dst[tuple(n)] += w
        paths = dst
    return sum(c*prod(J[l]+k[l]-J[i]-k[i] for l in range(r) for i in range(l))
               for k,c in paths.items())

def layer81(J):
    r = len(J)
    N = r-1+max(J)
    S = comb(r,2)+sum(J)
    X = 1<<(2+(factorial(r)*(N+1)**S).bit_length())
    ps = [[1,0,0,0,0]]
    for n in range(1,N+1):
        p = [X,0,0,0,0]
        for h in range(1,n):
            p = [(X+h)*p[d]+((n-h)*p[d-1] if d else 0) for d in range(5)]
        ps.append(p)
    dp = {0:[1,0,0,0,0]}
    for i in range(r):
        nxt = {}
        for mask,p in dp.items():
            for l,j in enumerate(J):
                if mask>>l&1:
                    continue
                q = ps[i+j]
                sign = 1-2*((mask>>(l+1)).bit_count()%2)
                v = nxt.setdefault(mask|(1<<l),[0]*5)
                for d in range(5):
                    v[d] += sign*sum(p[e]*q[d-e] for e in range(d+1))
        dp = nxt
    v = dp[(1<<r)-1][4]
    out = []
    for t in range(S+1):
        c = (v+X//2)%X-X//2
        if c:
            out.append((t,S-t-4,4,c))
        v = (v-c)//X
    assert not v
    return out

counts = Counter()
first = {}
start = monotonic()
for r in range(2,7):
    blocks = 0
    timed = False
    for levels in ((0,1),(0,2),(0,5),(0,13),(0,1,2),(0,1,4),(0,3,4),(0,3,7)):
        G = levels[-1]
        patterns = ((2,1),(2,2),(3,1)) if len(levels)==2 else ((2,1,1),)
        for frozen in sorted({(),(1,),(G,),tuple(range(1,min(3,G,r-1)+1)),
                              tuple(sorted({max(1,G//2),G}))}):
            if len(frozen)>=r:
                continue
            pats = [m for m in patterns if all(n<=r-sum(u<=h for u in frozen)
                                              for h,n in zip(levels,m))]
            if not pats:
                continue
            for P in sorted({tuple(range(r)),tuple(range(1,r+1)),
                             tuple(i+(i>=r//2) for i in range(r))}):
                answers = test_block(P,levels,frozen,pats)
                blocks += 1
                for m,coords in answers.items():
                    for Q,c in coords.items():
                        counts[m,(c>0)-(c<0)] += 1
                        if c>=0 or m in first:
                            continue
                        # Choose actual active columns with Newton offsets Q.
                        # This gives the adverse coordinate multiplier exactly 1.
                        J = tuple(1+u for u in frozen)+tuple(G+2+q for q in Q)
                        H = tuple(1+h for h,n in zip(levels,m) for _ in range(n))
                        recombined = sum(w*det([[comb(v,z) if z<=v else 0 for v in Q] for z in Z])
                                         for Z,w in coords.items() if w)
                        g = group(J,H)
                        if P == tuple(range(r)):
                            assert recombined*prod(factorial(i) for i in P)==g
                        first[m] = (r,P,levels,frozen,Q,c)
                        print("negative Newton coordinate",m,first[m],"J,H",J,H,
                              "recombined auxiliary alternant",recombined,"pure Vandermonde group",g,
                              "actual quartic (x,a,b,coefficient)",layer81(J),flush=True)
                if monotonic()-start>215:
                    timed = True
                    break
            if timed: break
        if timed: break
    print("r",r,"completed mixed blocks",blocks,"rank sweep complete",not timed,
          "cumulative Newton signs (+,0,-)",
          {m:tuple(counts[m,s] for s in (1,0,-1)) for m,_ in counts},flush=True)
    if timed: break
print("first obstruction by pattern:",first)
```
