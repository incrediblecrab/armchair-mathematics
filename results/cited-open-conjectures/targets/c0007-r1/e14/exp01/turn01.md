```python
from itertools import combinations as C, combinations_with_replacement as CW, permutations, product
from collections import Counter, defaultdict
from functools import reduce
from math import comb
from operator import or_
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
A = range(4)
pairs = list(C(A, 2))
multi = [x for x in range(1, 16) if x.bit_count() >= 2]
P = defaultdict(list)

# Regenerate a superset of the remaining profiles, not just ones named in the log.
for s in (26, 27, 28):
    for r in range(5, s-20):
        multisets = [z for z in CW(multi, r) if sum(x.bit_count()-1 for x in z) == s-21]
        for m in CW(range(5), 4):
            if sum(m) != 21-r:
                continue
            perms = [p for p in permutations(A) if tuple(m[i] for i in p) == m]
            maps = [[sum(1 << p[i] for i in A if x >> i & 1) for x in range(16)] for p in perms]
            for z in multisets:
                d = tuple(m[i] + sum(x >> i & 1 for x in z) for i in A)
                if min(d) < 6:
                    continue
                if any(2+m[i]+m[j]+z.count((1<<i)|(1<<j)) > 12 for i,j in pairs):
                    continue
                if any(tuple(sorted(f[x] for x in z)) < z for f in maps):
                    continue
                P[s].append((m,z,d))

def matrix(m,z):
    support = [1<<i for i in A for _ in range(m[i])] + list(z)
    M = [[0]*25 for _ in range(25)]
    nv = fixed = 0
    for i,j in C(range(25),2):
        if i < 4:
            b = -1 if j >= 4 and support[j-4] >> i & 1 else 0
        elif support[i-4] == support[j-4] and support[i-4].bit_count() == 1:
            b = -1
        else:
            b = 1 << nv
            nv += 1
        M[i][j] = M[j][i] = b
        fixed += (b == -1)
    return M,fixed

def reduced(m,z,M):
    cl = []
    p = 4
    for n in m:
        cl.append(range(p,p+n))
        p += n
    out = set()
    for q in range(1,min(5,len(z))+1):
        for I in C(range(len(z)),q):
            J = reduce(or_, (z[i] for i in I))
            Q = tuple(p+i for i in I)
            for K in C([i for i in A if J>>i&1],max(0,J.bit_count()+1-q)):
                for X in product(*(cl[i] for i in K)):
                    c = reduce(or_, (M[a][b] for a,b in C(Q+X,2)), 0)
                    assert c >= 0
                    out.add(c)
    return out

def irredundant(F):
    out = set()
    for x in sorted(F,key=int.bit_count):
        y = x
        while y and y not in out:
            y = (y-1)&x
        if y not in out:
            out.add(x)
    return out

target = None
for s,L in P.items():
    sizes = []
    for m,z,d in L:
        M,fixed = matrix(m,z)
        F = reduced(m,z,M)
        sizes.append(len(F))
        if s == 26 and m == (4,4,4,4) and sorted(Counter(z).values()) == [1,1,1,2] and sorted(d)==[6,6,7,7]:
            # Specify the named profile by its entire support orbit.
            named = (10,10,5,9,6)
            orbit = {tuple(sorted(sum(1<<p[i] for i in A if x>>i&1) for x in named))
                     for p in permutations(A)}
            if z in orbit:
                target = m,z,d
                direct = {reduce(or_, (M[a][b] for a,b in C(V,2)),0) for V in C(range(25),5)}
                direct.discard(-1)
                H = irredundant(F)
                assert H == irredundant(direct)
                print("s26 direct five-set audit:",z,"fixed",fixed,"optional budgets",89-fixed,90-fixed,
                      "distinct direct/reduced",len(direct),len(F),"prime sizes",
                      sorted(Counter(x.bit_count() for x in H).items()),flush=True)
    print("s/profile count/reduced clause range",s,len(L),(min(sizes),max(sizes)),flush=True)
assert target is not None

# Exact catalogue for a two-anchor sector of size 12: its other two anchors
# complete ANY red triangle to a K5. No assumption about where its vertices lie.
V = range(12)
E = list(C(V,2))
idx = {e:i+1 for i,e in enumerate(E)}
cnf = [[idx[a,b],idx[a,c],idx[b,c]] for a,b,c in C(V,3)]
cnf += [[-idx[a,f],-idx[b,f],-idx[b,e],-idx[c,e],-idx[c,d]] for a,b,c,d,e,f in C(V,6)]
models,blocks = [],[]
with Solver(name="g4",bootstrap_with=cnf) as g:
    while g.solve():
        bits = {x for x in g.get_model() if x>0}
        mask = sum(1<<(i-1) for i in bits)
        assert all(any((v>0)==(abs(v) in bits) for v in cl) for cl in cnf)
        models.append(mask)
        block = [-i if i in bits else i for i in range(1,67)]
        blocks.append(block)
        g.add_clause(block)
print("12-sector masks by blue size",sorted(Counter(x.bit_count() for x in models).items()),flush=True)

# Replay exhaustion independently of the enumerating solver's incremental state.
with Solver(name="g3",bootstrap_with=cnf+blocks,with_proof=True) as g:
    assert not g.solve()
    proof = g.get_proof() or []
steps = 0
with Solver(name="m22",bootstrap_with=cnf+blocks) as check:
    for line in proof+["0"]:
        if line.startswith("d"):
            continue
        cl = list(map(int,line.split()))[:-1]
        ok,_ = check.propagate(assumptions=[-x for x in cl])
        assert not ok, ("non-RUP addition",steps,cl)
        check.add_clause(cl)
        steps += 1
        if not cl:
            break
print("12-sector exhaustion replayed:",steps,"RUP additions",flush=True)

mins12 = {}
rooted = Counter()
root_examples = {}
for mask in sorted(models):
    row = [0]*12
    for k,(i,j) in enumerate(E):
        if mask>>k&1:
            row[i] |= 1<<j
            row[j] |= 1<<i
    for i,j in E:
        if row[i]>>j&1:
            continue
        l = row[i]&~row[j]
        r = row[j]&~row[i]
        u = row[i]&row[j]
        a,b = sorted((l.bit_count(),r.bit_count()))
        q = u.bit_count()
        assert a+b+q == 10
        key = a,b,q
        cost = mask.bit_count()-comb(a+1,2)-comb(b+1,2)-2*q
        mins12[key] = min(cost,mins12.get(key,1000))
        if key == (4,4,2):
            rooted[mask.bit_count()] += 1
            root_examples.setdefault(mask.bit_count(),(hex(mask),i,j))
print("s26 common-red sector: marked unordered root pairs across all ordered masks",
      sorted(rooted.items()),"examples (blue lex mask,roots)",root_examples,flush=True)

# For smaller sectors, enumerate optional-edge-minimal blockers. A singleton
# records its RED neighbours among the q double-support vertices. Two opposite
# singletons require a blue edge iff their recorded sets intersect. Two
# residuals with a common red singleton must also be blue.
def graphs(a,b,q):
    U = range(q)
    ep = list(C(U,2))
    uu = [sum(1<<k for k,(i,j) in enumerate(ep) if w>>i&1 and w>>j&1) for w in range(1<<q)]
    tris = [sum(1<<ep.index(e) for e in C(t,2)) for t in C(U,3)]
    def sides(n):
        for t in CW(range(1<<q),n):
            yield t, reduce(or_,(uu[w] for w in t),0), n*q-sum(w.bit_count() for w in t)
    left,right = list(sides(a)),list(sides(b))
    bins = defaultdict(list)
    for L,ul,dl in left:
        for R,ur,dr in right:
            if a==b and L>R:
                continue
            forced = ul|ur
            base = dl+dr+sum(bool(x&y) for x in L for y in R)
            for h in range(1<<len(ep)):
                if h&forced != forced or any(not h&t for t in tris):
                    continue
                if any(h>>k&1 and not forced>>k&1 and all((h^(1<<k))&t for t in tris)
                       for k in range(len(ep))):
                    continue
                bins[base+h.bit_count()].append((L,R,h))
    return bins

def sector(L,R,h,q):
    a,b = len(L),len(R)
    left = list(range(2,2+a))
    right = list(range(2+a,2+a+b))
    U = list(range(2+a+b,2+a+b+q))
    n = 2+a+b+q
    B = [0]*n
    opt = []
    def add(i,j,optional=False):
        B[i] |= 1<<j
        B[j] |= 1<<i
        if optional:
            opt.append((i,j))
    for group in ([0]+left,[1]+right):
        for i,j in C(group,2):
            add(i,j)
    for u in U:
        add(0,u)
        add(1,u)
    for x,w in zip(left+right,L+R):
        for k,u in enumerate(U):
            if not (w>>k&1):
                add(x,u,True)
    for i,x in enumerate(left):
        for j,y in enumerate(right):
            if L[i]&R[j]:
                add(x,y,True)
    for k,(u,v) in enumerate(C(U,2)):
        if h>>k&1:
            add(u,v,True)
    # Sole blue edge of a triangle = private witness for sector minimality.
    if any(not (((1<<n)-1) & ~(B[x]|B[y]|(1<<x)|(1<<y))) for x,y in opt):
        return None
    return B

def orderable(B):
    n = len(B)
    def clique(S,k):
        if k==1:
            return bool(S)
        while S.bit_count()>=k:
            v = S&-S
            S ^= v
            if clique(S&B[v.bit_length()-1],k-1):
                return True
        return False
    if clique((1<<n)-1,6):
        return False
    twins = defaultdict(list)
    for i,x in enumerate(B):
        twins[x|(1<<i)].append(i)
    groups = list(twins.values())
    rem = list(map(len,groups))
    N = [[j for j,H in enumerate(groups) if i==j or B[G[0]]>>H[0]&1]
         for i,G in enumerate(groups)]
    adjpos = [0]*len(groups)
    def dfs(k,has_right,starts4):
        if k==n:
            return True
        bit = 1<<k
        for t in range(len(rem)):
            if not rem[t]:
                continue
            S = adjpos[t]
            if (S & (S-1)) & starts4:
                continue
            possible_c = S & has_right
            new4 = starts4
            if possible_c:
                new4 |= S & ((1<<(possible_c.bit_length()-1))-1)
            rem[t] -= 1
            for j in N[t]:
                adjpos[j] |= bit
            if dfs(k+1,has_right|S,new4):
                return True
            for j in N[t]:
                adjpos[j] ^= bit
            rem[t] += 1
        return False
    return dfs(0,0,0)

keys = {(m[i],m[j],z.count((1<<i)|(1<<j))) for L in P.values() for m,z,d in L for i,j in pairs}
costs = {}
for a,b,q in sorted(keys):
    n = 2+a+b+q
    if not q:
        value = 0
    elif n==12:
        value = mins12.get((a,b,q),1000)
    else:
        bins = graphs(a,b,q)
        value = 1000
        for c in sorted(bins):
            found = False
            for L,R,h in bins[c]:
                B = sector(L,R,h,q)
                if B is not None and orderable(B):
                    found = True
                    break
            if found:
                value = c
                break
    costs[a,b,q] = value
print("exact minimum optional blue edges per orderable sector (1000=infeasible)",sorted(costs.items()),flush=True)

for s,L in P.items():
    bounds = []
    for m,z,d in L:
        fixed = s+sum(comb(x,2) for x in m)
        sector_bound = fixed+sum(costs[m[i],m[j],z.count((1<<i)|(1<<j))] for i,j in pairs)
        sector_bound += (1+sum(6-x.bit_count() for x in z if x.bit_count()>2))//2
        degree_bound = (s+sum(x*y for x,y in zip(m,d))+6*len(z)+1)//2
        bounds.append(max(sector_bound,degree_bound))
        if (m,z,d)==target:
            print("named s26 profile:",m,z,d,"sector and degree bounds",sector_bound,degree_bound)
    print("s",s,"survive necessary sector+degree bounds at 89,90:",
          [sum(b<=e for b in bounds) for e in (89,90)],"of",len(L),flush=True)
print("elapsed",round(monotonic()-start,2))
```
