```python
from itertools import combinations, chain
from functools import cache
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
L = list(combinations(range(7), 2))
eligible = (10,13,14,15,16,17,18,19,20)
orders = ((0,8,1,7,2,6,3,5,4),(8,0,7,1,6,2,5,3,4))
T = 10**8
def ep(u,v):
    return min(u,v),max(u,v)

# Keep the entire left end, the entire right end, and all middle
# vertices of selected private witnesses. Fill unused middle slots
# arbitrarily. This induced-order relaxation leaves all original
# middle edges free and does not assume criticality survives deletion
# for ANY edge except those whose complete witnesses are retained.
templates = []
for m in (5,6,7):
    for S in combinations(range(7),m):
        labels = S+tuple(range(7,7+9-m))
        for order in orders:
            q = [labels[j] for j in order]
            inner,req = [],[[] for _ in range(9-m)]
            for u,v in zip(q,q[1:]):
                a,b = ep(u,v)
                assert a<7
                if b<7: inner.append(L.index((a,b)))
                else: req[b-7].append(a)
            templates.append((frozenset(inner),tuple(tuple(sorted(s)) for s in req)))
endcycles = [{L.index(p) for p in ((a,b),(b,c),(c,d),(a,d))}
             for a,b,c,d in combinations(range(7),4)]

def solve(g,sec,ass=()):
    timer = Timer(sec,g.interrupt)
    timer.start()
    try:
        return g.solve_limited(assumptions=list(ass),expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        g.clear_interrupt()

def check(cs,f):
    f.seek(0)
    h = sha256()
    cnt = 0
    with Minisat22() as v:
        ok = True
        for c in cs:
            if ok: ok = v.add_clause(c,no_return=False)
        for line in chain(f,(b"0",)):
            w=line.split()
            if not w or w[0]==b"d": continue
            assert w[-1]==b"0"
            c=list(map(int,w[:-1]))
            if ok and v.propagate(assumptions=[-x for x in c])[0]:
                return False,cnt,"non-RUP"
            cnt+=1
            h.update(b" ".join(w)+b"\n")
            if not c: return True,cnt,h.hexdigest()
            if cnt%4096==0 and monotonic()>start+282:
                return False,cnt,"checker timeout"
            if ok: ok=v.add_clause(c,no_return=False)

@cache
def small(n):
    E={p:j for j,p in enumerate(combinations(range(n),2),1)}
    cs=[tuple(E[ep(s[a],s[b])] for a,b in zip(o,o[1:]))
        for s in combinations(range(n),9) for o in orders]
    cs += [(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
           for a,b,c,d in combinations(range(n),4)]
    return E,cs,Glucose4(bootstrap_with=cs)

profiles={}
for mask in range(512):
    blue={i for j,i in enumerate(eligible) if mask>>j&1}
    if not blue or min(blue) not in (10,13,14,15): continue
    if any(c<=blue for c in endcycles): continue
    w={x:set() for x in blue}
    for inner,req in templates:
        hit=inner&blue
        if len(hit)!=1: continue
        E,cs,g=small(7+len(req))
        ass=[E[p] if j in blue else -E[p] for j,p in enumerate(L)]
        ass += [-E[a,7+h] for h,need in enumerate(req) for a in need]
        if g.solve(assumptions=ass):
            w[next(iter(hit))].add(req)
    if all(w.values()):
        profiles[mask]=(min(blue),w)
assert len(profiles)==99
print("starting normalized left profiles by branch:",
      {j:sum(i==j for i,w in profiles.values()) for j in (10,13,14,15)},flush=True)

# Do not rely on an unverified local UNSAT result in any new proof.
# The q bound and existential templates below use ALL combinatorially
# possible witnesses for the fixed mask, even locally impossible ones.
def instance(mask, selected):
    i,w=profiles[mask]
    blue=set(w)
    families={x:{req for inner,req in templates if inner&blue=={x}}
              for x in selected}
    q=min(14,sum(max(map(len,ws)) for ws in families.values()))
    n=14+q
    V=range(n)
    pairs=list(combinations(V,2))
    E={p:j for j,p in enumerate(pairs,1)}
    R=[(n-1-b,n-1-a) for a,b in L]
    units=[E[p] if j in blue else -E[p] for j,p in enumerate(L)]
    units.extend(-E[p] for p in R[:i])
    # Irrelevant end edges are red in a normalized K28, including when
    # their relevance on the compressed order might be different.
    units.extend(-E[R[j]] for j in range(i,21) if j not in eligible)
    fixed=set(units)
    clauses=set()
    nv=len(pairs)
    def fresh():
        nonlocal nv
        nv+=1
        return nv
    def add(*xs):
        s=set(xs)
        if T in s or s&fixed: return
        s={x for x in s if x!=-T and -x not in fixed}
        if not any(-x in s for x in s): clauses.add(tuple(sorted(s)))
    @cache
    def path(k,l,r,d):
        if r-l+1<k: return -T
        if k==1: return T
        z=fresh()
        skip=path(k,l+1,r,1) if d else path(k,l,r-1,0)
        tail=path(k-1,l,r-1,0) if d else path(k-1,l+1,r,1)
        add(-skip,z)
        add(E[l,r],-tail,z)
        return z
    for a,b in pairs:
        if b-a>=8:
            add(E[a,b],-path(8,a+1,b,1))
            add(E[a,b],-path(8,a,b-1,0))
    for a,b,c,d in combinations(V,4):
        add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
    @cache
    def match(req,h):
        if not req: return T
        if h-6<len(req): return -T
        skip=match(req,h-1)
        take=(match(req[:-1],h-1), *(-E[a,h] for a in req[-1]))
        z=fresh()
        for x in take: add(-z,skip,x)
        return z
    for x,ws in families.items():
        add(*(match(req,n-1) for req in sorted(ws)))
    # Small, direct implicates of avoidance near either almost-red end.
    for side in (0,1):
        for inner,req in templates:
            if len(req)>3: continue
            end=R if side else L
            inside=[E[end[j]] for j in inner]
            if any(x in fixed for x in inside): continue
            if sum(-x in fixed for x in inside)<2: continue
            for out in combinations(range(7,n),len(req)):
                cross=[E[ep(n-1-a,n-1-h)] if side else E[a,h]
                       for h,need in zip(out,req) for a in need]
                add(*inside,*cross)
    return [[x] for x in units]+sorted(clauses,key=lambda c:(len(c),c)),n,E,units

def census(model,E,units):
    pos={x for x in model if x>0}
    assert all((abs(x) in pos)==(x>0) for x in units)
    B=[[False]*28 for _ in range(28)]
    for (a,b),x in E.items(): B[a][b]=B[b][a]=x in pos
    print("larger blue neighbors:",[[b for b in range(a+1,28) if B[a][b]]
                                    for a in range(28)],flush=True)
    F=G=C=s9=s4=0
    for a,b,c,d,e,f,g,h,i in combinations(range(28),9):
        s9+=1
        if not B[a][i]:
            F+=not (B[i][b] or B[b][h] or B[h][c] or B[c][g] or
                    B[g][d] or B[d][f] or B[f][e])
            G+=not (B[a][h] or B[h][b] or B[b][g] or B[g][c] or
                    B[c][f] or B[f][d] or B[d][e])
    for a,b,c,d in combinations(range(28),4):
        s4+=1
        C+=B[a][b] and B[b][c] and B[c][d] and B[d][a]
    print("independent census",s9,s4,F,G,C,flush=True)
    assert (s9,s4,F,G,C)==(6906900,20475,0,0,0)

checked=[]
unknown=[]
lower_sat=[]
found=False
for i in (15,14,13,10):
    masks=sorted((m for m,(j,w) in profiles.items() if j==i),
                 key=lambda m:(-m.bit_count(),m))
    for mask in masks:
        if monotonic()>start+246: break
        w=profiles[mask][1]
        # Include the pivot and then the most constrained other private
        # witnesses. Three witnesses permit projection to at most K26.
        picks=sorted(set(w)-{i},key=lambda x:(len(w[x]),x))
        selected=(i,*picks[:2])
        cs,n,E,units=instance(mask,selected)
        sec=min(4.5,max(0.1,start+250-monotonic()))
        with Glucose4(bootstrap_with=cs,with_proof=True) as g:
            ans=solve(g,sec)
            if ans is False:
                ok,steps,h=check(cs,g.prfile)
                if ok:
                    checked.append(mask)
                    print("certified normalized mask",mask,"branch",i,"induced K",n,
                          "retained private edges",selected,"RUP",steps,h,flush=True)
                else:
                    unknown.append(mask)
                    print("unresolved certificate",mask,steps,h,flush=True)
            elif ans is True:
                if n==28:
                    census(g.get_model(),E,units)
                    found=True
                    break
                lower_sat.append((mask,n))
            else:
                unknown.append(mask)
    print("through branch",i,"checked exclusions",len(checked),
          "SAT only on smaller orders",len(lower_sat),"timeouts",len(unknown),
          "elapsed",round(monotonic()-start,1),flush=True)
    if found or monotonic()>start+246: break
print("new checked end-minimal left masks",checked,
      "globally possible profile counts by first index",
      {i:sum(j==i and m not in checked for m,(j,w) in profiles.items())
       for i in (10,13,14,15)},"verified counterexample",found,flush=True)
```
