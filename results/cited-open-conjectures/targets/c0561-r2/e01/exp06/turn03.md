```python
from itertools import product, permutations, combinations_with_replacement
from math import comb, prod
from functools import lru_cache
from collections import Counter
from time import monotonic
from threading import Timer
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Resolve the harder centered boxes with an exact SAT test. If dropping
# coordinate i leaves only rank(h,q)+1 possible compressed vectors of degree
# <=q, an excess forces *all* of them, in every compression order.
@lru_cache(None)
def rank(h,q):
    if q<0: return 0
    if not h: return int(q==0)
    return sum(rank(h[1:],q-i) for i in range(min(q,h[0])+1))

def easy(h,q):
    return not h or max(h)>=q or rank(h,q)==rank(h,sum(h)//2)

@lru_cache(None)
def needs(m,d):
    out=set()
    for j in product(*(range(a//2+1) for a in m)):
        q=d-sum(j)
        if q<0: continue
        h=tuple(sorted(a-2*x for a,x in zip(m,j) if a>2*x))
        if not easy(h,q): out.add((h,q))
    return frozenset(out)

def solve(h,q,budget):
    deadline=monotonic()+budget
    k=len(h)
    V=list(product(*(range(a+1) for a in h)))
    goal=rank(h,q)+1
    clauses=[]
    nv=1
    T=1
    F=-1
    clauses.append([T])
    def new():
        nonlocal nv
        nv+=1
        return nv
    def add(c):
        if T not in c: clauses.append([a for a in c if a!=F])
    @lru_cache(None)
    def or_gate(xs):
        if not xs: return F
        if T in xs: return T
        if len(xs)==1: return xs[0]
        u=new()
        clauses.append([-u,*xs])
        clauses.extend([u,-a] for a in xs)
        return u
    def OR(xs):
        return or_gate(tuple(sorted(set(x for x in xs if x!=F))))
    def AND(xs):
        return -OR(-a for a in xs)
    def atmost(xs,b):
        nonlocal nv
        b-=sum(x==T for x in xs)
        xs=[x for x in xs if abs(x)!=1]
        if b<0: clauses.append([])
        elif b==0: clauses.extend([-x] for x in xs)
        elif b<len(xs):
            enc=CardEnc.atmost(xs,b,top_id=nv,encoding=EncType.cardnetwrk)
            nv=enc.nv
            clauses.extend(enc.clauses)
    X={v:(new() if sum(min(x,a-x) for x,a in zip(v,h))<=q else F) for v in V}
    down={}
    for v in V:
        incoming=[down[v[:i]+(v[i]-1,)+v[i+1:]] for i in range(k) if v[i]]
        below=OR(incoming)
        add([-X[v],-below])
        down[v]=OR([X[v],below])

    @lru_cache(None)
    def sorted_bits(xs):
        res=[]
        for x in xs:
            if x==F: continue
            carry=x
            for i,y in enumerate(res):
                res[i],carry=OR([y,carry]),AND([y,carry])
            res.append(carry)
        return tuple(res+[F]*(len(xs)-len(res)))
    def coords(shape):
        return product(*(range(a+1) for a in shape))
    def compress(grid,shape,j):
        out={}
        for w in coords(shape[:j]+shape[j+1:]):
            vs=[w[:j]+(i,)+w[j:] for i in range(shape[j]+1)]
            out.update(zip(vs,sorted_bits(tuple(grid[v] for v in vs))))
        return out

    # These are genuine cardinality lower bounds, not membership heuristics.
    # The compressed projection is a downset of the same size as the
    # antichain. For a fixed trace on other blocks, a fiber of length >=s+1
    # intersects every length-(h-s+1) window on the compressed axis.
    for i in range(k):
        if h[i]!=max(h): continue
        a=h[:i]+h[i+1:]
        W=list(coords(a))
        low=[w for w in W if sum(w)<=q]
        holes=len(low)-goal
        if holes<0: return 'UNSAT',0,0,None
        proj={w:OR(X[w[:i]+(x,)+w[i:]] for x in range(h[i]+1)) for w in W}
        orders=list(permutations(range(k-1)))
        if k==4 and len(V)>450:
            orders=[orders[0],orders[-1]]
        cache={():proj}
        for order in orders:
            for j in range(1,len(order)+1):
                prefix=order[:j]
                if prefix not in cache:
                    cache[prefix]=compress(cache[prefix[:-1]],a,prefix[-1])
            C=cache[order]
            for w in W:
                if sum(w)==q+1: add([-C[w]])
            if holes==0:
                for w in low:
                    if sum(w)==q: add([C[w]])
            else:
                free=[]
                for w in low:
                    # Missing w also costs every low-degree multiple of w.
                    space=tuple(b-x for b,x in zip(a,w))
                    count=sum(rank(space,z) for z in range(q-sum(w)+1))
                    if count>holes: add([C[w]])
                    else: free.append(-C[w])
                atmost(free,holes)

    # Disjunction of missing rectangles for each probe, with shared OR gates.
    # Rectangle gates are split along one axis; no tuple of patterns stands in
    # for a concrete trace unless the block symmetries realize every such trace.
    @lru_cache(None)
    def box(lo,hi):
        if lo==hi: return X[lo]
        i=max(range(k),key=lambda j:hi[j]-lo[j])
        mid=(lo[i]+hi[i])//2
        return OR([box(lo,hi[:i]+(mid,)+hi[i+1:]),
                   box(lo[:i]+(mid+1,)+lo[i+1:],hi)])
    for s in V:
        if sum(s)!=q+1: continue
        logits=set()
        for t in coords(s):
            hi=tuple(x+a-b for x,a,b in zip(t,h,s))
            z=box(t,hi)
            if z==F: break
            logits.add(-z)
        else:
            add(list(logits))
    if monotonic()>deadline: return 'build timeout',nv,len(clauses),None
    with Solver(name='g4',bootstrap_with=clauses) as solver:
        clock=Timer(max(.02,deadline-monotonic()),solver.interrupt)
        clock.daemon=True
        clock.start()
        try:
            ans=solver.solve_limited(expect_interrupt=True)
            model=set(solver.get_model()) if ans is True else set()
        finally:
            clock.cancel()
            clock.join()
        if ans is False: state='UNSAT'
        elif ans is None: state='solver timeout'
        else:
            state='local witness'
            A=[v for v in V if X[v]!=F and X[v] in model]
            assert len(A)>=goal
            assert not any(u!=v and all(x<=y for x,y in zip(u,v)) for u in A for v in A)
            cert=[]
            for s in V:
                if sum(s)!=q+1: continue
                t=next(t for t in coords(s) if not any(all(y<=x<=y+a-z for x,y,a,z in zip(f,t,h,s)) for f in A))
                cert.append((s,t))
            weight=sum(prod(comb(a,x) for x,a in zip(f,h)) for f in A)
            return state,nv,len(clauses),(h,q,len(A),goal-1,weight,comb(sum(h),q),A,cert)
    return state,nv,len(clauses),None

start=monotonic()
jobs={}
for n in range(10,25):
    for k in (2,3,4):
        for m in combinations_with_replacement(range(1,n),k):
            if sum(m)!=n or m in {(6,6,6),(2,8,8)}: continue
            if n>18 and k==4 and not(m[0]==1 or m[-1]-m[0]<=2): continue
            for d in range(4,(n-2)//2+1):
                jobs[m,d]=needs(m,d)
freq=Counter(z for need in jobs.values() for z in need)
# Prioritize formerly unresolved examples, boxes reused in several jobs,
# and the balanced four-block cases that are costly for width-only branching.
first=[((3,3,3,3),4),((3,3,3,4),5),((3,3,3,5),5),((3,3,4,4),5),
       ((3,4,4,4),5),((3,4,4,4),6),((1,5,5,5),6)]
order=[z for z in first if z in freq]
order+=sorted((z for z in freq if z not in order),
              key=lambda z:(-freq[z],prod(x+1 for x in z[0]),z))
results={}
witnesses=[]
for z in order:
    if monotonic()-start>242: break
    st,nv,nc,found=solve(*z,6 if z in first else 1.25)
    results[z]=st
    if len(results)<=15:
        print(z,st,"variables",nv,"clauses",nc,flush=True)
    if found:
        witnesses.append(found)
        if found[4]>found[5]: break
print("SAT results",dict(Counter(results.values())),"of",len(freq),"residuals")
covered=Counter()
for (m,d),need in jobs.items():
    if all(results.get(z)=='UNSAT' for z in need):
        covered[sum(m)]+=1
print("certified original parameter counts by n from this run alone",dict(sorted(covered.items())))
print("verified residuals",sorted(z for z in results if results[z]=='UNSAT'))
print("local witnesses (h,q,orbit count,local bound,size,conjectured bound,orbits,trace certificate):",witnesses[:2])
```
