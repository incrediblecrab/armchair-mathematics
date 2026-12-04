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
order = (0,8,1,7,2,6,3,5,4)
eligible = [10,13,14,15,16,17,18,19,20]
live = {16,48,80,144}
bits = L[17:]+R[16:]
cubes = [(1,2,4),(1,2,3,6),(1,3,4,7),(2,4),(1,3,4),(1,2,3),
         (1,5,6,7,8),(1,4,5,6),(1,2,5,9),(1,3,6,7),(1,3,5,9),
         (1,2,6,8,9),(1,4,7),(2,3,6,7,8),(3,4,6),(1,2,-5,6,7),
         (1,2,5,-6,-7,8),(3,4,5)]
def ep(u,v):
    return min(u,v),max(u,v)
def edge(u,v):
    return E[ep(u,v)]

# For a fixed pivot v, read its blue neighbors on ONE side in increasing
# order. In a blue triangle the earlier neighbor must have type 0 and
# the later one type 1, by the two arc flags. Thus all other type pairs
# force a red edge. Compute exactly the binary words that already force
# a red target using only these mandatory red edges.
forbidden = []
for m in range(512):
    word = tuple((m>>j)&1 for j in range(9))
    def forced(q):
        return all((word[min(a,b)],word[max(a,b)])!=(0,1)
                   for a,b in zip(q,q[1:]))
    if forced(order) or forced(tuple(8-j for j in order)):
        forbidden.append(word)
init = final = 0
take = [0,0]
for j,w in enumerate(forbidden):
    init |= 1<<(10*j)
    final |= 1<<(10*j+9)
    for k,b in enumerate(w):
        take[b] |= 1<<(10*j+k)

# Minimal acyclic automaton of words containing no forbidden subsequence.
# Both monochromatic length-nine words are forbidden, so its live part
# has depth at most 16. State 0 is the unique rejecting state.
children = [(0,0)]
intern = {}
@cache
def build(D):
    if D & final:
        return 0
    ch = tuple(build(D | ((D & take[b])<<1)) for b in (0,1))
    if ch not in intern:
        intern[ch] = len(children)
        children.append(ch)
    return intern[ch]
initial = build(init)
@cache
def ways(s,k):
    if not s: return 0
    if not k: return 1
    return sum(ways(t,k-1) for t in children[s])
dist = [0]
for a,b in children[1:]:
    dist.append(1+min(dist[a],dist[b]))
print("mandatory-red neighborhood language: forbidden 9-letter words",
      len(forbidden),"live DFA states",len(children)-1,
      "admissible words by length 9..17",[ways(initial,k) for k in range(9,18)],
      flush=True)
assert ways(initial,17)==0

def instance(mask):
    units = [E[p] if j in eligible and mask>>eligible.index(j)&1 else -E[p]
             for j,p in enumerate(L)] + [-E[p] for p in R[:16]]
    fixed = set(units)
    T = 10**8
    cs = set()
    nv = len(E)
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    def simp(x):
        return T if x in fixed else -T if -x in fixed else x
    def add(*c):
        s = {simp(x) for x in c}
        if T not in s and not any(-x in s for x in s):
            cs.add(tuple(sorted(s-{-T})))

    arc = {p:fresh() for p in P if 1<p[1]-p[0]<27}
    for a,b,c in combinations(V,3):
        for p,x,y,d in (((a,c),(a,b),(b,c),1),((a,b),(a,c),(b,c),-1),
                        ((b,c),(a,b),(a,c),-1)):
            if p in arc:
                add(-E[x],-E[y],d*arc[p])
    @cache
    def product(x,y):
        if -T in (x,y) or x==-y: return -T
        if x==T or x==y: return y
        if y==T: return x
        z=fresh()
        add(-z,x)
        add(-z,y)
        add(z,-x,-y)
        return z
    @cache
    def ext(s,r,t):
        if s==T or r==-T or t==-T: return s
        if s==-T: return product(r,t)
        if s==r or s==t: return s
        if r==T and t==T: return T
        z=fresh()
        add(-s,z)
        add(-r,-t,z)
        add(-z,s,r)
        add(-z,s,t)
        return z

    @cache
    def inside(u,v,k):
        if k==0: return T
        if abs(u-v)-1<k: return -T
        w=u+(1 if u<v else -1)
        z=ext(inside(w,v,k),simp(-edge(v,w)),inside(v,w,k-1))
        if k>1: add(-z,inside(u,v,k-1))
        return z
    @cache
    def outside(u,v,k):
        if k==0: return T
        cap=min(2*(27-v),2*u+1) if u<v else min(2*v,2*(27-u)+1)
        if k>cap: return -T
        w=v+(1 if u<v else -1)
        z=ext(outside(u,w,k),simp(-edge(w,u)),outside(w,u,k-1))
        if k>1: add(-z,outside(u,v,k-1))
        return z

    # As in turn 11, use a blue-inclusion-minimal representative. A blue
    # edge must have a private path witness; red edges cannot have one.
    for (a,b),e in E.items():
        witnesses=set()
        for u,v in ((a,b),(b,a)):
            for k in range(8):
                x,y=outside(u,v,k),inside(u,v,7-k)
                if -T in (x,y): continue
                add(e,-x,-y)
                if -e not in fixed: witnesses.add(product(x,y))
        if -e not in fixed:
            add(-e,*sorted(witnesses))
    for cube in cubes:
        for side in (0,1):
            c=[-E[R[16]]] if side else []
            for v in cube:
                a,b=bits[abs(v)-1]
                x=E[27-b,27-a] if side else E[a,b]
                c.append(-x if v>0 else x)
            add(*c)
    for m in range(16,512,32):
        if m not in live:
            add(*(-E[R[x]] if m>>j&1 else E[R[x]] for j,x in enumerate(eligible)))

    before=len(cs)
    # Use the long side of each endpoint of an actually blue left edge.
    # Deleting any letter preserves acceptance. Hence the transition
    # that skips a vertex can be propagated even when vw is blue.
    for v in sorted({v for p in L if E[p] in fixed for v in p}):
        ws=[w for w in range(v+1,28) if -edge(v,w) not in fixed]
        @cache
        def ok(h,s):
            if not s: return -T
            if len(ws)-h < dist[s]: return T
            w=ws[h]
            z=fresh()
            p=ep(v,w)
            a=arc.get(p, T if (w-v)%28==27 else -T)
            blue=edge(v,w)
            add(-z,ok(h+1,s))
            add(-z,-blue,a,ok(h+1,children[s][0]))
            add(-z,-blue,-a,ok(h+1,children[s][1]))
            return z
        add(ok(0,initial))
        ok.cache_clear()
    return [[x] for x in units]+sorted(cs,key=lambda c:(len(c),c)),units,nv,len(cs)-before

def rup(cs,f,deadline):
    # Rebuild periodically, retaining only currently active verified
    # additions. Keeping all input clauses is sound. This avoids replay
    # against hundreds of thousands of already-deleted learned clauses.
    f.seek(0)
    h=sha256()
    cnt=0
    active={}
    v=Minisat22()
    try:
        def load():
            for c in chain(cs,active.values()):
                if not v.add_clause(c,no_return=False):
                    return False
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
for mask in (144,80,48,16):
    cs,units,nv,new=instance(mask)
    sec=min(80,start+208-monotonic())
    if sec<4: break
    print("branch 16, normalized left mask",mask,"variables",nv,
          "clauses",len(cs),"neighborhood DFA clauses",new,flush=True)
    with Glucose4(bootstrap_with=cs,with_proof=True) as g:
        t=Timer(sec,g.interrupt)
        t.start()
        try:
            ans=g.solve_limited(expect_interrupt=True)
        finally:
            t.cancel()
            t.join()
            g.clear_interrupt()
        print("solver",ans,"conflicts",g.accum_stats()["conflicts"],flush=True)
        if ans is True:
            census(g.get_model(),units)
            break
        if ans is False:
            ok,steps,h=rup(cs,g.prfile,start+281)
            print("normalized mask proof",mask,ok,steps,h,flush=True)
            if ok:
                checked.append(mask)
                live.remove(mask)
        else:
            print("unresolved",mask,flush=True)
print("new checked masks",checked,"branch-16 normalized masks left",sorted(live),flush=True)
```
