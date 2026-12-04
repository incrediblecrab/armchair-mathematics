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
eligible = [10,13,14,15,16,17,18,19,20]
live = {16,48,80}
rank = (0,8,1,7,2,6,3,5,4)
def edge(a,b):
    return E[min(a,b),max(a,b)]

def instance(mask):
    units = [E[p] if j in eligible and mask>>eligible.index(j)&1 else -E[p]
             for j,p in enumerate(L)] + [-E[p] for p in R[:16]]
    fixed = set(units)
    T = 10**8
    nv = len(E)
    cs = set()
    known = fixed.copy()
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    def simp(x):
        return T if x in known else -T if -x in known else x
    def add(*c):
        t = {simp(x) for x in c}
        if T not in t and not any(-x in t for x in t):
            cs.add(tuple(sorted(t-{-T})))

    arc = {p:fresh() for p in P if 1<p[1]-p[0]<27}
    for a,b,c in combinations(V,3):
        for p,x,y,d in (((a,c),(a,b),(b,c),1),((a,b),(a,c),(b,c),-1),
                        ((b,c),(a,b),(a,c),-1)):
            if p in arc:
                add(-E[x],-E[y],d*arc[p])

    gates = {}
    @cache
    def make(andgate,xs):
        z = fresh()
        gates[z] = andgate,xs
        if andgate:
            for x in xs: add(-z,x)
            add(z,*(-x for x in xs))
        else:
            for x in xs: add(-x,z)
            add(-z,*xs)
        vals = [simp(x) for x in xs]
        if (all(x==T for x in vals) if andgate else T in vals):
            known.add(z)
        elif (-T in vals if andgate else all(x==-T for x in vals)):
            known.add(-z)
        return z

    def gate(andgate,xs):
        xs = set(xs)
        identity = T if andgate else -T
        if -identity in xs: return -identity
        xs.discard(identity)
        if not xs: return identity
        if len(xs)==1: return next(iter(xs))
        return make(andgate,tuple(sorted(xs)))
    def both(x,y):
        return gate(True,(x,y))
    def either(x,y):
        return gate(False,(x,y))
    def red(a,b):
        x = -edge(a,b)
        # Keep fixed-blue leaves symbolically: they too need private witnesses.
        return T if x in fixed else x

    @cache
    def inward(l,r,k,d):
        if not k: return T
        if r-l<k: return -T
        if d:
            skip = inward(l+1,r,k,1)
            tail = inward(l,r-1,k-1,0)
        else:
            skip = inward(l,r-1,k,0)
            tail = inward(l+1,r,k-1,1)
        return either(skip,both(red(l,r),tail))

    terms = []
    def split(lo,hi):
        if hi-lo<8: return
        mid = (lo+hi+1)//2
        # A red path spanning this cut has a nonempty prefix of crossing
        # edges followed by a suffix entirely in its last endpoint's half.
        # A = ends at left a, arriving from >= b; B = ends at right b,
        # arriving from <= a. Every prefix edge crosses this same cut.
        @cache
        def A(a,b,k):
            if k==0: return T
            if a<lo or b>hi: return -T
            if (k+1)//2>hi-b+1 or k//2>a-lo: return -T
            return either(A(a,b+1,k),both(red(a,b),B(a-1,b,k-1)))
        @cache
        def B(a,b,k):
            if k==0: return T
            if a<lo or b>hi: return -T
            if (k+1)//2>a-lo+1 or k//2>hi-b: return -T
            return either(B(a-1,b,k),both(red(a,b),A(a,b+1,k-1)))
        for k in range(1,9):
            terms.extend(both(A(a,mid,k),inward(a,mid-1,8-k,0))
                         for a in range(lo,mid))
            terms.extend(both(B(mid-1,b,k),inward(mid,b,8-k,1))
                         for b in range(mid,hi+1))
        split(lo,mid-1)
        split(mid,hi)
    split(0,27)
    root = gate(False,terms)
    add(-root)
    primal = list(gates.items())

    # Reverse the monotone path circuit. At an OR either child has the
    # parent's context; at an AND it also needs its sibling to be red.
    # Each represented monomial is a simple path (no repeated edge).
    # Thus blue leaf e has a context iff flipping e alone creates a path.
    context = {root:{T}}
    for z,(andgate,xs) in reversed(primal):
        ways = context.pop(z,())
        if not ways: continue
        ctx = gate(False,ways)
        if ctx==-T: continue
        for j,x in enumerate(xs):
            if simp(x)==T: continue
            witness = ctx
            if andgate:
                assert len(xs)==2
                witness = both(ctx,simp(xs[1-j]))
            if witness!=-T:
                context.setdefault(x,set()).add(witness)
    for x in E.values():
        if -x not in fixed:
            add(-x,*(context.get(-x,())))

    # Previously certified normalized masks when the right pivot is blue.
    for m in range(16,512,32):
        if m not in live or (mask in (48,80) and m in (48,80)):
            add(*(-E[R[x]] if m>>j&1 else E[R[x]] for j,x in enumerate(eligible)))

    # Redundant direct path constraints using almost-complete end cliques.
    for side in (0,1):
        for k in (6,7):
            for S in combinations(range(7),k):
                for O in combinations(range(7,28),9-k):
                    t = S+O
                    if side: t=tuple(27-j for j in reversed(t))
                    for s in (t,t[::-1]):
                        q = [s[j] for j in rank]
                        c = [edge(a,b) for a,b in zip(q,q[1:])]
                        if sum(-x in fixed for x in c)>=3: add(*c)
    # Keep every simplified-away constant as a unit in the checked CNF.
    cnf = [[x] for x in sorted(known)]+sorted(cs,key=lambda c:(len(c),c))
    return cnf,units,nv,len(primal),len(gates)-len(primal)

# Independent combinatorial check of the split and its bounds: count
# paths on an all-red K28 instead of OR-ing their existence.
def count_split(lo,hi):
    if hi-lo<8: return 0
    from math import comb
    mid = (lo+hi+1)//2
    @cache
    def A(a,b,k):
        if not k: return 1
        if a<lo or b>hi or (k+1)//2>hi-b+1 or k//2>a-lo: return 0
        return A(a,b+1,k)+B(a-1,b,k-1)
    @cache
    def B(a,b,k):
        if not k: return 1
        if a<lo or b>hi or (k+1)//2>a-lo+1 or k//2>hi-b: return 0
        return B(a-1,b,k)+A(a,b+1,k-1)
    z = count_split(lo,mid-1)+count_split(mid,hi)
    for k in range(1,9):
        z += sum(A(a,mid,k)*comb(mid-1-a,8-k) for a in range(lo,mid))
        z += sum(B(mid-1,b,k)*comb(b-mid,8-k) for b in range(mid,hi+1))
    return z
assert count_split(0,27)==2*6906900
print("exact all-red split-circuit path count:",count_split(0,27),flush=True)

def rup(cs,f,deadline):
    f.seek(0)
    active={}
    h=sha256()
    cnt=0
    v=Minisat22()
    try:
        def load():
            for c in chain(cs,active.values()):
                if not v.add_clause(c,no_return=False): return False
            return True
        ok=load()
        for line in chain(f,(b"0",)):
            w=line.split()
            if not w: continue
            if w[0]==b"d":
                active.pop(tuple(sorted(map(int,w[1:-1]))),None)
                continue
            assert w[-1]==b"0"
            c=list(map(int,w[:-1]))
            if ok and v.propagate(assumptions=[-x for x in c])[0]:
                return False,cnt,"non-RUP"
            cnt+=1
            h.update(b" ".join(w)+b"\n")
            if not c: return True,cnt,h.hexdigest()
            active[tuple(sorted(c))]=c
            if ok: ok=v.add_clause(c,no_return=False)
            if cnt%32768==0:
                if monotonic()>deadline: return False,cnt,"checker timeout"
                if ok:
                    v.delete()
                    v=Minisat22()
                    ok=load()
    finally:
        v.delete()

def census(model,units):
    pos={x for x in model if x>0}
    assert all((abs(x) in pos)==(x>0) for x in units)
    B=[[False]*28 for _ in V]
    for (a,b),x in E.items(): B[a][b]=B[b][a]=x in pos
    print("larger blue neighbors:",[[b for b in range(a+1,28) if B[a][b]]
                                    for a in V],flush=True)
    F=G=C=s9=s4=0
    for a,b,c,d,e,f,g,h,i in combinations(V,9):
        s9+=1
        if not B[a][i]:
            F+=not (B[i][b] or B[b][h] or B[h][c] or B[c][g] or
                    B[g][d] or B[d][f] or B[f][e])
            G+=not (B[a][h] or B[h][b] or B[b][g] or B[g][c] or
                    B[c][f] or B[f][d] or B[d][e])
    for a,b,c,d in combinations(V,4):
        s4+=1
        C+=B[a][b] and B[b][c] and B[c][d] and B[a][d]
    print("independent census",s9,s4,F,G,C,flush=True)
    assert (s9,s4,F,G,C)==(6906900,20475,0,0,0)

checked=[]
for mask in (80,48,16):
    cs,units,nv,np,nd=instance(mask)
    sec=min(68,start+221-monotonic())
    if sec<3: break
    print("branch 16, normalized left mask",mask,"variables",nv,"clauses",len(cs),
          "path/context gates",np,nd,flush=True)
    with Glucose4(bootstrap_with=cs,with_proof=True) as s:
        timer=Timer(sec,s.interrupt)
        timer.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        print("solver",ans,"conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is True:
            census(s.get_model(),units)
            break
        if ans is False:
            ok,steps,h=rup(cs,s.prfile,start+281)
            print("normalized mask proof",mask,ok,steps,h,flush=True)
            if ok:
                checked.append(mask)
                live.remove(mask)
        else:
            print("unresolved",mask,flush=True)
print("new checked masks",checked,"branch-16 normalized masks left",sorted(live),flush=True)
```
