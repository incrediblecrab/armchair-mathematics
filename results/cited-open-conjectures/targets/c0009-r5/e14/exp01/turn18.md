```python
from itertools import combinations, chain
from functools import cache
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(28)
P = list(combinations(V,2))
E = {p:j for j,p in enumerate(P,1)}
L = list(combinations(range(7),2))
R = [(27-b,27-a) for a,b in L]
eligible = (10,13,14,15,16,17,18,19,20)
orders = ((0,8,1,7,2,6,3,5,4),(8,0,7,1,6,2,5,3,4))
T = 10**8
def ep(a,b):
    return min(a,b),max(a,b)
def e(a,b):
    return E[ep(a,b)]

templates = []
for k in (5,6,7):
    for S in combinations(range(7),k):
        labels = S+tuple(range(7,7+9-k))
        for order in orders:
            q = [labels[j] for j in order]
            inner,req = [],[[] for _ in range(9-k)]
            for u,v in zip(q,q[1:]):
                a,b = ep(u,v)
                if b<7:
                    inner.append(L.index((a,b)))
                else:
                    req[b-7].append(a)
            templates.append((frozenset(inner),tuple(tuple(sorted(s)) for s in req)))

@cache
def local(n):
    D = {p:j for j,p in enumerate(combinations(range(n),2),1)}
    cs = [tuple(D[ep(s[a],s[b])] for a,b in zip(o,o[1:]))
          for s in combinations(range(n),9) for o in orders]
    cs += [(-D[a,b],-D[b,c],-D[c,d],-D[a,d])
           for a,b,c,d in combinations(range(n),4)]
    return D,Glucose4(bootstrap_with=cs)

old = {248,472,344,456,460,204,332}
prof = {}
for m in range(1,512):
    b = {j for h,j in enumerate(eligible) if m>>h&1}
    i = min(b)
    if i not in (10,13,14,15) or m in old: continue
    possible = set()
    for inside,req in templates:
        hit = b&inside
        if len(hit)!=1 or hit<=possible: continue
        D,g = local(7+len(req))
        ass = [D[p] if j in b else -D[p] for j,p in enumerate(L)]
        ass += [-D[a,7+h] for h,need in enumerate(req) for a in need]
        if g.solve(assumptions=ass):
            possible.update(hit)
    if possible==b:
        prof[m] = i
assert len(prof)==92

def instance(i):
    units = [E[L[i]], *(-E[p] for j in range(21)
                         if j<i or j not in eligible for p in (L[j],R[j]))]
    fixed = set(units)
    nv = len(E)
    cs = set()
    def fresh():
        nonlocal nv
        nv+=1
        return nv
    def simp(x):
        return T if x in fixed else -T if -x in fixed else x
    def add(*xs):
        s = {simp(x) for x in xs}
        if T not in s and not any(-x in s for x in s):
            cs.add(tuple(sorted(s-{-T})))
    @cache
    def AND(xs):
        z = fresh()
        for x in xs: add(-z,x)
        add(z,*(-x for x in xs))
        return z
    def conj(xs):
        s={simp(x) for x in xs}
        if -T in s or any(-x in s for x in s): return -T
        s.discard(T)
        if not s: return T
        if len(s)==1: return next(iter(s))
        return AND(tuple(sorted(s)))
    def disj(xs):
        return -conj(-x for x in xs)

    # Given an end-minimal counterexample, add blue non-end edges until
    # saturated. If an end edge becomes dispensable, delete it and repeat.
    # No move ever reverses, so a simultaneous extremal representative
    # exists. Only claim profile exclusions for this normalized search.
    @cache
    def arc(a,b):
        return tuple((a+h)%28 for h in range(1,(b-a)%28))
    @cache
    def two(a,b):
        return disj(conj((e(a,c),e(c,b))) for c in arc(a,b))
    ends=set(L+R)
    for (a,b),x in E.items():
        add(-two(a,b),-two(b,a))
        witnesses=[]
        for u,v in ((a,b),(b,a)):
            for c in arc(u,v):
                p,q = e(u,c),two(c,v)
                add(-x,-p,-q)
                if (a,b) not in ends:
                    witnesses.append(conj((p,q)))
        if (a,b) not in ends:
            # Adding a missing cyclic edge closes C4 exactly when there
            # is a three-edge blue chain along one of its two arcs.
            add(x,*witnesses)

    @cache
    def path(k,l,r,d):
        if r-l+1<k: return -T
        if k==1: return T
        skip = path(k,l+1,r,1) if d else path(k,l,r-1,0)
        tail = path(k-1,l,r-1,0) if d else path(k-1,l+1,r,1)
        return disj((skip,conj((-E[l,r],tail))))
    for a,b in P:
        if b-a>=8:
            add(E[a,b],-path(8,a+1,b,1))
            add(E[a,b],-path(8,a,b-1,0))

    @cache
    def match(side,req,h):
        if not req: return T
        if h-6<len(req): return -T
        v = 27-h if side else h
        return disj((match(side,req,h-1),
                     conj((match(side,req[:-1],h-1),
                           *(-e(27-a if side else a,v) for a in req[-1])))))
    for side,end in enumerate((L,R)):
        wits={x:[] for x in eligible if x>=i}
        for inner,req in templates:
            ce=[E[end[x]] for x in sorted(inner)]
            if sum(simp(t)==T for t in ce)>1: continue
            z=match(side,req,27)
            add(-z,*ce)
            for x in inner:
                if x in wits:
                    wits[x].append(conj((z,*(-E[end[y]] for y in inner if x!=y))))
        for x,ws in wits.items():
            add(-E[end[x]],*ws)
    return [[u] for u in units]+sorted(cs,key=lambda c:(len(c),c)),units,nv

def solve(g,sec,ass=()):
    t=Timer(sec,g.interrupt)
    t.start()
    try:
        return g.solve_limited(assumptions=list(ass),expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        g.clear_interrupt()

def replay(cs,g):
    f=g.prfile
    f.seek(0)
    h=sha256()
    cnt=0
    with Minisat22() as v:
        ok=True
        for c in cs:
            if ok: ok=v.add_clause(c,no_return=False)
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

def census(model,units):
    pos={x for x in model if x>0}
    assert all((abs(x) in pos)==(x>0) for x in units)
    B=[[False]*28 for _ in V]
    for (a,b),x in E.items(): B[a][b]=B[b][a]=x in pos
    print("larger blue neighbors:",[[b for b in range(a+1,28) if B[a][b]]
                                    for a in V],flush=True)
    F=G=C=s9=s4=0
    for a,b,c,d,e0,f,g,h,i in combinations(V,9):
        s9+=1
        if not B[a][i]:
            F+=not (B[i][b] or B[b][h] or B[h][c] or B[c][g] or
                    B[g][d] or B[d][f] or B[f][e0])
            G+=not (B[a][h] or B[h][b] or B[b][g] or B[g][c] or
                    B[c][f] or B[f][d] or B[d][e0])
    for a,b,c,d in combinations(V,4):
        s4+=1
        C+=B[a][b] and B[b][c] and B[c][d] and B[a][d]
    print("independent census",s9,s4,F,G,C,flush=True)
    assert (s9,s4,F,G,C)==(6906900,20475,0,0,0)

checked=set()
found=False
for i in (10,13,14,15):
    cs,root,nv=instance(i)
    cubes={m:[E[L[x]] if m>>j&1 else -E[L[x]] for j,x in enumerate(eligible) if x>i]
           for m,b in prof.items() if b==i}
    pending=set(cubes)
    print("normalized branch",i,L[i],"variables",nv,"clauses",len(cs),
          "starting masks",len(pending),flush=True)
    until=min(start+245,monotonic()+56)
    with Glucose4(bootstrap_with=cs) as g:
        tried=set()
        while pending-tried and monotonic()<until:
            m=max(pending-tried,key=lambda x:(x.bit_count(),
                  min(((x^y).bit_count() for y in tried),default=0),-x))
            tried.add(m)
            ans=solve(g,min(3.2,max(0.1,until-monotonic())),cubes[m])
            if ans is True:
                census(g.get_model(),root+cubes[m])
                found=True
                break
            if ans is None: continue
            core=g.get_core() or []
            assert set(core)<=set(cubes[m])
            cnf=cs+[[x] for x in core]
            with Glucose4(bootstrap_with=cnf,with_proof=True) as cert:
                ans=solve(cert,min(8,max(0.1,start+253-monotonic())))
                if ans is True:
                    census(cert.get_model(),root+core)
                    found=True
                    break
                if ans is None: continue
                ok,steps,h=replay(cnf,cert)
            if ok:
                cover={p for p in pending if set(core)<=set(cubes[p])}
                checked.update(cover)
                pending-=cover
                print("checked saturated cube",i,"left literals",core,
                      "masks",sorted(cover),"RUP",steps,h,flush=True)
                g.add_clause([-x for x in core])
            else:
                print("unchecked",i,m,steps,h,flush=True)
    print("branch",i,"tried",len(tried),"unresolved masks",len(pending),flush=True)
    if found or monotonic()>start+245: break
print("new exclusions for simultaneous end-minimal/non-end-saturated representatives:",
      sorted(checked),"remaining by first index",
      {i:sum(j==i and m not in checked for m,j in prof.items()) for i in (10,13,14,15)},
      "verified counterexample",found,flush=True)
```
