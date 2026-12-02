```python
from itertools import combinations, product
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

start = monotonic()
deadline = start + 275
V = tuple(range(15))
A, B = V[:7], V[7:]
cross = {(i, i+7) for i in range(3)} | {(10,3),(10,4),(11,5),(12,6)}
inside = [(u,v) for block in (A,B) for u in block for v in block if u != v]
assert len(inside) == 98
edges = inside + sorted(cross)
pool = IDPool()
arc = {e: pool.id() for e in inside}
T = pool.id()
F = -T
cnf = [[T]]
O = [pool.id() for _ in V]
endpts = {i:e for e,i in arc.items()}

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def card(lits, kind, bound):
    enc = getattr(CardEnc, kind)(lits=list(lits), bound=bound, vpool=pool,
                                 encoding=EncType.seqcounter)
    cnf.extend(enc.clauses)

@lru_cache(None)
def or_cached(xs):
    if not xs: return F
    if len(xs) == 1: return xs[0]
    v = pool.id()
    cnf.append([-v, *xs])
    cnf.extend([v,-x] for x in xs)
    return v

def OR(xs):
    s = set(xs)
    if T in s or any(-x in s for x in s): return T
    s.discard(F)
    return or_cached(tuple(sorted(s)))

def AND(xs):
    return -OR(-x for x in xs)

# At h=12 the no-(3,3) condition actually forces z=0; this is not
# an identification of either physical block with a degree class.
# h >= max(x,y)+4z+t, x+y=15-z. Thus z>=2 is impossible.
# For z=1 we would have x,y>=6 and t<=1. Removing Z and the heads
# of the t arcs from X to Y would disconnect X from Y.
# For z=0 the same cut gives t>=3, hence 6<=x,y<=9 and t<=4.
for u in V:
    for outgoing, flag in ((True,O[u]),(False,-O[u])):
        i = 0 if outgoing else 1
        d = sum(e[i] == u for e in cross)
        xs = [arc[e] for e in inside if e[i] == u]
        for c in combinations(xs,len(xs)-(3-d)+1):
            cnf.append(list(c))
        for c in combinations(xs,len(xs)-(4-d)+1):
            cnf.append([-flag,*c])
        for c in combinations(xs,4-d):
            cnf.append([flag,*(-x for x in c)])
cnf.append([-O[10]])  # b3 has total outdegree 3, hence one interior successor
card(O,'atleast',6)
card(O,'atmost',9)
heavy = {(u,v):AND((O[u],-O[v],arc.get((u,v),T))) for u,v in edges}
lightlight = [AND((-O[u],O[v],arc.get((u,v),T))) for u,v in edges]
card(heavy.values(),'equals',12)
card(lightlight,'atleast',3)
card(lightlight,'atmost',4)

# Only interchange vertices by automorphisms of the planted fork.
for left,right in [((0,7),(1,8)),((1,8),(2,9)),((3,),(4,)),
                   ((5,11),(6,12)),((13,),(14,))]:
    for val in product((0,1), repeat=2*len(left)):
        if val[:len(left)] > val[len(left):]:
            cnf.append([-O[i] if b else O[i] for i,b in zip(left+right,val)])

# A local state records the surviving left and right sides of a
# putative directed cut. Enumerate the opposite block independently.
def states(block):
    outcross = {u:sum(1<<v for x,v in cross if x==u) for u in block}
    incross = {v:sum(1<<u for u,y in cross if y==v) for v in block}
    ans = [[] for _ in range(3)]
    whole = sum(1<<u for u in block)
    for s in range(3):
        for deleted in combinations(block,s):
            live = whole ^ sum(1<<u for u in deleted)
            L = live
            while True:
                R = live ^ L
                ll, rr = tuple(bits(L)), tuple(bits(R))
                p = q = 0
                for u in ll: p |= outcross[u]
                for v in rr: q |= incross[v]
                os, ins = {}, {}
                for u in block:
                    os[u] = len(block)-1+outcross[u].bit_count()-(len(rr) if L>>u&1 else 0)
                    if u == 10: os[u] = min(3,os[u])
                    ins[u] = len(block)-1+incross[u].bit_count()-(len(ll) if R>>u&1 else 0)
                bad = sum(1<<u for u in block if min(os[u],ins[u])<3 or max(os[u],ins[u])<4)
                M = 0
                possible = []
                for u in ll:
                    for v in rr:
                        j = arc[u,v]
                        M |= 1<<(j-1)
                        if (u != 10 and os[u]>=3 and ins[v]>=3 and
                            ins[u]>=3 and os[v]>=3 and not (bad & ~((1<<u)|(1<<v)))):
                            possible.append(j)
                if not bad or possible:
                    ans[s].append((L,R,p,q,M,not bad,tuple(possible)))
                if not L: break
                L = (L-1) & live
    return ans

sa,sb = states(A),states(B)
sc = set()
options = {j:set() for j in endpts}
for loc,remote in ((sa,sb),(sb,sa)):
    for s in range(3):
        others = [r for r in remote[2-s] if r[5]]
        for L,R,p,q,M,ok,es in loc[s]:
            ext = set()
            for l,r,_,__,N,___,____ in others:
                if p&r or q&l: continue
                ext.add(N)
                if ok and (L|l) and (R|r):
                    sc.add(M|N)
            if not es or not ext: continue
            if 0 in ext:
                ext = (0,)
            else:
                minimal = []
                for N in sorted(ext,key=lambda m:(m.bit_count(),m)):
                    if not any(n & N == n for n in minimal):
                        minimal.append(N)
                ext = tuple(minimal)
            for j in es:
                options[j].add((M ^ (1<<(j-1)),ext))
assert 0 not in sc
for m in sorted(sc):
    cnf.append([i+1 for i in bits(m)])
print("SC cut clauses:",len(sc),"interior witness options:",
      sum(map(len,options.values())),"base vars/clauses:",pool.top,len(cnf),
      "setup seconds:",round(monotonic()-start,2),flush=True)

# Independent definition-level checker: contract the SCCs separately
# inside each surviving block, then test the resulting quotient.
deletions = [sum(1<<u for u in S) for d in range(3) for S in combinations(V,d)]
def failures(rows,first=False):
    pred = [sum(1<<u for u in V if rows[u]>>v&1) for v in V]
    def reach(seed,live,rs):
        seen = frontier = seed
        while frontier:
            nxt = 0
            for u in bits(frontier): nxt |= rs[u]
            frontier = nxt & live & ~seen
            seen |= frontier
        return seen
    @lru_cache(None)
    def parts(live):
        todo, ans = live,[]
        while todo:
            b = todo & -todo
            C = reach(b,live,rows) & reach(b,live,pred)
            f = g = 0
            for u in bits(C):
                f |= rows[u]
                g |= pred[u]
            ans.append((C,f,g))
            todo ^= C
        return ans
    failed = []
    for S in deletions:
        P = parts(127 & ~S) + parts(32640 & ~S)
        for direction in (1,2):
            seen = P[0][0]
            while True:
                old = seen
                nbr = 0
                for part in P:
                    if part[0]&seen: nbr |= part[direction]
                for C,_,__ in P:
                    if nbr&C: seen |= C
                if old == seen: break
            if seen != (32767 ^ S):
                failed.append(tuple(bits(S)))
                break
        if first and failed: break
    return failed

best = 99
def inspect(model,tag):
    global best
    pos = set(x for x in model if x>0)
    rows = [0]*15
    for u,v in edges:
        if (u,v) in cross or arc[u,v] in pos: rows[u] |= 1<<v
    indeg = [sum(r>>v&1 for r in rows) for v in V]
    outdeg = [r.bit_count() for r in rows]
    H = [(u,v) for u,v in edges if rows[u]>>v&1 and outdeg[u]>3 and indeg[v]>3]
    assert len(H)==12 and all(min(a,b)==3 and max(a,b)>3 for a,b in zip(indeg,outdeg))
    assert outdeg[10]==3 and not failures(rows)
    cert,rem = {},[]
    for u,v in H:
        r = rows.copy()
        r[u] ^= 1<<v
        w = failures(r,True)
        if w: cert[u,v] = w[0]
        else: rem.append((u,v))
    assert not (set(rem)&cross)
    if len(rem)<best:
        best=len(rem)
        print(tag,"121/121; heavy critical",len(cert),"/12; internal",
              sum(e not in cross for e in cert),"/",sum(e not in cross for e in H),
              "rows",rows,"separators",cert,"removable",rem,flush=True)
    return len(rem),[-arc[e] if arc[e] in pos else arc[e] for e in inside]

def timed(s,assumptions,seconds):
    seconds = min(seconds,deadline-monotonic())
    if seconds<=0: return None
    t=Timer(seconds,s.interrupt)
    t.daemon=True
    t.start()
    try:
        return s.solve_limited(assumptions=assumptions,expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

with Solver(name='g4',bootstrap_with=cnf) as solver:
    for i in range(4):
        res=timed(solver,[],8)
        if res is not True:
            print("base sample solve:",res,flush=True)
            break
        _,block=inspect(solver.get_model(),"base "+str(i))
        solver.add_clause(block)

@lru_cache(None)
def absent(m):
    return AND(-(i+1) for i in bits(m))
@lru_cache(None)
def extension(ext):
    return OR(absent(n) for n in ext)

violations=[]
for j,opts in options.items():
    witnessed=OR(AND((absent(m),extension(ext))) for m,ext in sorted(opts))
    violations.append(AND((heavy[endpts[j]],-witnessed)))
violations=[v for v in violations if v!=F]
tot=ITotalizer(lits=violations,ubound=12,top_id=pool.top)
cnf.extend(tot.cnf.clauses)
digest=sha256()
for c in cnf: digest.update((' '.join(map(str,c))+' 0\n').encode())
print("joint formula",tot.top_id,len(cnf),"clause-stream sha256",digest.hexdigest(),flush=True)
with Solver(name='g4',bootstrap_with=cnf) as solver:
    lo,hi=0,min(best,12)
    d=0
    while lo<hi and monotonic()<deadline-2:
        res=timed(solver,[-tot.rhs[d]],145 if d==0 else 55)
        print("at most",d,"removable internal heavy arcs:",res,
              "conflicts",solver.accum_stats()['conflicts'],
              "seconds",round(monotonic()-start,1),flush=True)
        if res is False:
            lo=d+1
        elif res is True:
            actual,_=inspect(solver.get_model(),"joint")
            assert actual<=d
            hi=min(hi,actual)
        else:
            if hi-lo<=1: break
            new=(lo+hi)//2
            if new==d: break
            d=new
            continue
        d=(lo+hi)//2 if hi-lo>1 else lo
    print("minimum removable at h=12: lower",lo,"upper",
          best if best<99 else "no verified model",flush=True)
tot.delete()
```
