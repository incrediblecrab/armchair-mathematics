```python
from itertools import combinations as C, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

# Joint owner/chirotope search. A parity contradiction learns a clause on
# just the flat owners used in the contradiction, not on one full cover.
N = 19
P = 18
ALL = (1 << N) - 1
trip = list(C(range(N), 3))
BR = {}
for k, abc in enumerate(trip, 1):
    for a,b,c in permutations(abc):
        BR[a,b,c] = (1 << k) | ((int(a>b)+int(a>c)+int(b>c)) & 1)

@lru_cache(None)
def pts(mask):
    return tuple(i for i in range(N) if mask >> i & 1)

@lru_cache(None)
def equations(flat):
    F = pts(flat)
    if len(F) < 3: return ()
    out = pts(ALL ^ flat)
    if not out: return ()
    a,b = F[:2]
    j = out[0]
    ans = []
    for c,d in list(C(F,2))[1:]:
        q = BR[a,b,j] ^ BR[c,d,j]
        ans.extend(q ^ BR[a,b,i] ^ BR[c,d,i] for i in out[1:])
    return tuple(ans)

def insert(basis, x, deps):
    while x > 1:
        k = x.bit_length()-1
        z = basis.get(k)
        if z is None:
            basis[k] = (x,deps)
            return None
        x ^= z[0]
        deps |= z[1]
    return deps if x else None

def parity(named):
    basis = {}
    for flat,dep in named:
        for x in equations(flat):
            core = insert(basis,x,dep)
            if core is not None: return core,basis
    return None,basis

def gp(flats, basis):
    # Reorient points to fix a maximal independent set of triple signs.
    # This gauge is used only after the owner assignment is fixed.
    zero = {t for f in flats for t in C(pts(f),3)}
    basis = dict(basis)
    gau = {}
    for k,t in enumerate(trip,1):
        if t in zero: continue
        m = sum(1<<i for i in t)
        while m:
            h = m.bit_length()-1
            if h not in gau:
                gau[h] = m
                assert insert(basis,1<<k,0) is None
                break
            m ^= gau[h]

    expr = {0:1}
    for k in range(1,len(trip)+1):
        if k not in basis:
            expr[k] = 1<<k
            continue
        x = basis[k][0] ^ (1<<k)
        e = 0
        while x:
            t = x & -x
            e ^= expr[t.bit_length()-1]
            x ^= t
        expr[k] = e
    chi = {t:(None if tuple(sorted(t)) in zero else expr[v.bit_length()-1]^(v&1))
           for t,v in BR.items()}
    needed = set()
    for a in range(N):
        for b,c,d,e in C([i for i in range(N) if i!=a],4):
            ts = []
            for x,y,z in ((chi[a,b,c],chi[a,d,e],0),
                          (chi[a,b,d],chi[a,c,e],1),
                          (chi[a,b,e],chi[a,c,d],0)):
                if x is not None and y is not None: ts.append(x^y^z)
            if not ts: continue
            if len(ts)==1: return None
            u = ts[0]^ts[1]
            v = u if len(ts)==2 else ts[0]^ts[2]
            if u==1 or v==1 or u^v==1: continue
            if not (u or v): return None
            needed.add(tuple(sorted((u,v))))

    cnf = []
    nex = len(trip)
    cache = {}
    def lit(x):
        nonlocal nex
        if x&1: return -lit(x^1)
        if x in cache: return cache[x]
        t = x & -x
        if x==t: return t.bit_length()-1
        a,b = lit(t),lit(x^t)
        nex += 1
        z = cache[x] = nex
        cnf.extend(([-a,-b,-z],[a,b,-z],[-a,b,z],[a,-b,z]))
        return z
    for u,v in needed:
        cnf.append([lit(q) for q in set((u,v)) if q])
    with Solver(name='g4',bootstrap_with=cnf) as s:
        if not s.solve(): return None
        pos = set(x for x in s.get_model() or [] if x>0)
    value = sum(1<<k for k in pos if k<=len(trip))
    def ev(x): return ((value & x).bit_count()^(x&1))&1
    assert all(ev(u) or ev(v) for u,v in needed)
    return ''.join('0' if t in zero else '-' if ev(chi[t]) else '+' for t in trip)

# Validate the sign equations and full GP routine on a fixed, exactly
# realizable 19-point control, with many collinearities.
control = [(i,i*i%7,1) for i in range(19)]
def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
CF = {sum(1<<k for k in range(N) if not det(control[i],control[j],control[k]))
      for i,j in C(range(N),2)}
w = 1 | sum(1<<k for k,(i,j,h) in enumerate(trip,1) if det(control[i],control[j],control[h])<0)
assert all((x&w).bit_count()%2==0 for f in CF for x in equations(f))
bad,bs = parity([(f,0) for f in CF])
assert bad is None and gp(CF,bs) is not None
print("Realizable control passed:",len(CF),"rank-two flats",flush=True)

def sec(long):
    return tuple(sorted(set(long) | {x for i,j in C(range(9),2)
                 if not any((x:=(1<<i)|(1<<j)) & l == x for l in long)}
                 )) if long else tuple((1<<i)|(1<<j) for i,j in C(range(9),2))

def structure(G,A):
    return tuple(sorted(G)),tuple(sorted(A))
R = structure((2,4,24,225,256),(11,21,38,40,48,68,72,130,144,257,288,338,396))
B = structure((11,48,68,128,256),(21,24,38,40,72,130,144,225,257,288,338,396))
R6 = structure((7,504),(9,10,12,17,18,20,33,34,36,65,66,68,129,130,132,257,258,260))
B6 = structure((1,2,4,504),(11,12,18,21,33,38,65,66,68,129,130,132,257,258,260))
R3 = structure((50,76,129,256),(7,36,41,66,81,138,148,257,258,260,280,480))
B3 = structure((8,16,38,65,128,256),(11,12,18,21,33,66,68,129,130,132,257,258,260,504))

def perm_mask(x,g): return sum(1<<g[i] for i in pts(x))
@lru_cache(None)
def autos(G,A):
    cells = defaultdict(list)
    for i in range(9):
        cells[tuple(sorted(g.bit_count() for g in G if g>>i&1)),
              tuple(sorted(a.bit_count() for a in A if a>>i&1))].append(i)
    cells = list(cells.values())
    ans = []
    gs,aa = set(G),set(A)
    for pp in product(*(permutations(c) for c in cells)):
        g = list(range(9))
        for c,p in zip(cells,pp):
            for i,j in zip(c,p): g[i]=j
        if all(perm_mask(x,g) in gs for x in G) and all(perm_mask(x,g) in aa for x in A):
            ans.append(tuple(g))
    return ans

def variants(S):
    G,A = S
    long = tuple(sorted(x for x in G+A if x.bit_count()>=3))
    lines = sec(long)
    group = autos((),long)
    seen = set()
    ans = []
    def visit(rem, chosen):
        if not rem:
            gg = tuple(sorted(chosen))
            if gg in seen: return
            seen.update(tuple(sorted(perm_mask(x,g) for x in gg)) for g in group)
            aa = tuple(x for x in lines if x not in gg)
            if len(aa)>=9 and max(sum(x>>i&1 for x in aa) for i in range(9))<=7:
                ans.append((gg,aa))
            return
        t = rem&-rem
        for x in (t,)+lines:
            if x&t and x&rem==x: visit(rem^x,chosen+(x,))
    visit(511,())
    return ans

def solve_pair(S,Z,deadline):
    G,A=S; H,Bb=Z
    n,m=len(A),len(Bb)
    U=lambda h,j: 1+9*h+j
    T=lambda h,i: 1+9*(n+h)+i
    cnf=[]
    def amo(xs): cnf.extend([-u,-v] for u,v in C(xs,2))
    fixed=[(g | (1<<P),0) for g in G]+[((h<<9) | (1<<P),0) for h in H]
    variables = {}
    for side,lines,fun in ((0,A,U),(1,Bb,T)):
        for h,x in enumerate(lines):
            row=[fun(h,j) for j in range(9)]
            cnf.append(row); amo(row)
            for j,v in enumerate(row):
                variables[v] = (x | (1<<(9+j))) if not side else ((x<<9) | (1<<j))
        for j in range(9): cnf.append([fun(h,j) for h in range(len(lines))])
    dr=[sum(x>>i&1 for x in A) for i in range(9)]
    db=[sum(x>>j&1 for x in Bb) for j in range(9)]
    slack=81-sum(dr)-sum(db)
    if slack<0: return "incidence-UNSAT",Counter(),None
    for i in range(9):
        for j in range(9):
            c=[U(h,j) for h,x in enumerate(A) if x>>i&1]+[T(h,i) for h,x in enumerate(Bb) if x>>j&1]
            amo(c)
            if slack==0 or dr[i]==7 or db[j]==7: cnf.append(c)
    for h,x in enumerate(A):
        for j in range(9):
            if x.bit_count()+db[j]>9: cnf.append([-U(h,j)])
    for h,x in enumerate(Bb):
        for i in range(9):
            if x.bit_count()+dr[i]>9: cnf.append([-T(h,i)])

    # Sound cheap symmetry: minimum possible first owner in each orbit of
    # the opposing color, independently in the first red row only.
    ga,gb=autos(G,A),autos(H,Bb)
    for j in range(9):
        if j>min(g[j] for g in gb): cnf.append([-U(0,j)])
    ident=tuple(range(9))
    actions=[]
    Ai={x:i for i,x in enumerate(A)}; Bi={x:i for i,x in enumerate(Bb)}
    def thinning(g):
        return g if len(g)<=12 else g[::max(1,len(g)//12)][:12]
    for g,k in product(thinning(ga),thinning(gb)):
        if g==k==ident: continue
        mp={}
        for h,x in enumerate(A):
            q=Ai[perm_mask(x,g)]
            for j in range(9): mp[U(h,j)]=U(q,k[j])
        for h,x in enumerate(Bb):
            q=Bi[perm_mask(x,k)]
            for i in range(9): mp[T(h,i)]=T(q,g[i])
        actions.append(mp)
    stat=Counter()
    with Solver(name='g4',bootstrap_with=cnf) as s:
        while monotonic()<deadline:
            s.conf_budget(30000)
            ok=s.solve_limited()
            if ok is None: continue
            if not ok: return "UNSAT",stat,None
            active=[v for v in s.get_model() if v in variables]
            named=fixed+[(variables[v],1<<v) for v in active]
            core,basis=parity(named)
            if core is not None:
                ids=[v for v in active if core>>v&1]
                # Shrink long supports to give the SAT search reusable lemmas.
                if len(ids)>9:
                    j=0
                    while j<len(ids):
                        trial=ids[:j]+ids[j+1:]
                        cc,_=parity(fixed+[(variables[v],1<<v) for v in trial])
                        if cc is None: j+=1
                        else: ids=[v for v in trial if cc>>v&1]; j=0
                assert parity(fixed+[(variables[v],0) for v in ids])[0] is not None
                stat["parity"]+=1
                stat["max_core"]=max(stat["max_core"],len(ids))
            else:
                signs=gp([f for f,d in named],basis)
                if signs is not None:
                    return "GP-feasible",stat,([variables[v] for v in active],signs)
                ids=active
                stat["GP"]+=1
            clauses={tuple(sorted(-v for v in ids))}
            clauses.update(tuple(sorted(-mp[v] for v in ids)) for mp in actions)
            for cl in clauses: s.add_clause(cl)
            stat["clauses"]+=len(clauses)
    return "UNKNOWN",stat,None

start=monotonic()
V=variants(R)
def passes(a,b):
    g,x=a; h,y=b
    if max(z.bit_count() for z in g+h)<2: return False
    slack=81-sum(z.bit_count() for z in x+y)
    return slack>=0 and slack+sum(2-z.bit_count() for z in g+h+x+y)>=3
pool=[(a,b) for i,a in enumerate(V) for b in V[i:] if passes(a,b)]
pool.sort(key=lambda t:(-sum(x.bit_count() for s in t for x in s[1]),t))
print("Seed unmarked type:",tuple(sorted(x for x in R[0]+R[1] if x.bit_count()>=3)),
      "marked variants:",len(V),"family pairs after full-set budget/Melchior:",len(pool),flush=True)
cases=[("known sweep-SAT",R,B,40),("known sweep-UNSAT",R3,B3,15),
       ("previous budget cutoff",R6,B6,35)]
cases.extend((f"family {i}",a,b,5) for i,(a,b) in enumerate(pool))
results=Counter(); digest=sha256(); examples={}
for label,a,b,seconds in cases:
    if monotonic()-start>235: break
    ans,st,model=solve_pair(a,b,min(start+245,monotonic()+seconds))
    results[ans]+=1
    digest.update(repr((label,a,b,ans)).encode())
    if not label.startswith("family") or ans not in examples:
        print(label,ans,dict(st),flush=True)
    examples.setdefault(ans,(label,a,b))
    if model is not None:
        print("GP-feasible pair, nine-bit p-groups/off-lines:",a,b)
        print("Mixed owned flats (19-bit masks, p at 18):",model[0])
        print("Lexicographic unordered triple signs, not real coordinates:",model[1],flush=True)
        break
print("Outcomes (family can overlap seeds):",dict(results),"digest",digest.hexdigest())
print("First representatives:",examples)
print("Seconds:",round(monotonic()-start,1))
```
