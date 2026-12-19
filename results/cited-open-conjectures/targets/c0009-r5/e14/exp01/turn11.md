```python
from itertools import combinations, chain
from functools import cache
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(28)
P = list(combinations(V, 2))
E = {p:j for j,p in enumerate(P,1)}
L = list(combinations(range(7),2))
R = [(27-b,27-a) for a,b in L]
eligible = [10,13,14,15,16,17,18,19,20]
live = {16,48,80,144,208,272}
bits = L[17:]+R[16:]
cubes = [(1,2,4),(1,2,3,6),(1,3,4,7),(2,4),(1,3,4),(1,2,3),
         (1,5,6,7,8),(1,4,5,6),(1,2,5,9),(1,3,6,7),(1,3,5,9),
         (1,2,6,8,9),(1,4,7),(2,3,6,7,8),(3,4,6),(1,2,-5,6,7),
         (1,2,5,-6,-7,8),(3,4,5)]
order = (0,8,1,7,2,6,3,5,4)
def edge(a,b):
    return E[min(a,b),max(a,b)]
def refl(p):
    return 27-p[1],27-p[0]
def direct(t):
    q = [t[j] for j in order]
    return tuple(edge(x,y) for x,y in zip(q,q[1:]))

extra = []
for m in (6,7):
    for S in combinations(range(7),m):
        for O in combinations(range(7,28),9-m):
            t = S+O
            u = tuple(27-j for j in reversed(t))
            extra.extend(direct(h) for h in (t,t[::-1],u,u[::-1]))
cycles = [(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
          for a,b,c,d in combinations(V,4)]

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
    for c in cycles:
        if any(-x in fixed for x in c):
            add(*c)
    for c in extra:
        if sum(-x in fixed for x in c)>=3:
            add(*c)

    @cache
    def and2(x,y):
        if -T in (x,y) or x==-y: return -T
        if x==T or x==y: return y
        if y==T: return x
        z=fresh()
        add(-z,x)
        add(-z,y)
        add(z,-x,-y)
        return z

    @cache
    def extend(skip,red,tail):
        if skip==T or red==-T or tail==-T: return skip
        if skip==-T: return and2(red,tail)
        if skip==red or skip==tail: return skip
        if red==T and tail==T: return T
        z=fresh()
        add(-skip,z)
        add(-red,-tail,z)
        add(-z,skip,red)
        add(-z,skip,tail)
        return z

    # These thresholds do NOT test the color of the pivot edge uv.
    # I: k red directed edges strictly inward after (u,v).
    # O: k red directed edges strictly outward before (u,v).
    @cache
    def I(u,v,k):
        if k==0: return T
        if abs(u-v)-1<k: return -T
        w=u+(1 if u<v else -1)
        z=extend(I(w,v,k),simp(-edge(v,w)),I(v,w,k-1))
        if k>1: add(-z,I(u,v,k-1))
        return z
    @cache
    def O(u,v,k):
        if k==0: return T
        cap=min(2*(27-v),2*u+1) if u<v else min(2*v,2*(27-u)+1)
        if k>cap: return -T
        w=v+(1 if u<v else -1)
        z=extend(O(u,w,k),simp(-edge(w,u)),O(w,u,k-1))
        if k>1: add(-z,O(u,v,k-1))
        return z

    # In a blue-inclusion-minimal avoiding coloring, uv is blue IFF
    # recoloring it red completes a red target through it. The prefix
    # lies outside [u,v] and the suffix inside, so they concatenate.
    # Once the normalized ends are critical, further blue deletions in
    # the middle cannot destroy their private witnesses.
    critical = 0
    for (a,b),e in E.items():
        witnesses = set()
        for u,v in ((a,b),(b,a)):
            for k in range(8):
                x,y = O(u,v,k),I(u,v,7-k)
                if -T in (x,y): continue
                add(e,-x,-y)
                if -e not in fixed:
                    witnesses.add(and2(x,y))
        if -e not in fixed:
            add(-e,*sorted(witnesses))
            critical += 1
    for cube in cubes:
        for side in (0,1):
            c=[-E[R[16]]] if side else []
            for v in cube:
                p=bits[abs(v)-1]
                x=E[refl(p) if side else p]
                c.append(-x if v>0 else x)
            add(*c)
    # If the right pivot is also blue, it can serve as the left pivot
    # under reflection. No order is imposed between the two profiles.
    for m in range(16,512,32):
        if m not in live:
            add(*(-E[R[x]] if m>>j&1 else E[R[x]] for j,x in enumerate(eligible)))
    return [[x] for x in units]+sorted(cs,key=lambda c:(len(c),c)),units,nv,critical

def rup(cs,f):
    f.seek(0)
    h=sha256()
    steps=0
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
                return False,steps,"non-RUP"
            steps+=1
            h.update(b" ".join(w)+b"\n")
            if not c: return True,steps,h.hexdigest()
            if steps%8192==0 and monotonic()>start+284:
                return False,steps,"checker timeout"
            if ok: ok=v.add_clause(c,no_return=False)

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
        C+=B[a][b] and B[b][c] and B[c][d] and B[d][a]
    print("independent census",s9,s4,F,G,C,flush=True)
    assert (s9,s4,F,G,C)==(6906900,20475,0,0,0)

checked=[]
for mask in (208,272,144,48,80,16):
    cs,units,nv,ncrit=instance(mask)
    seconds=min(72,start+227-monotonic())
    if seconds<3: break
    print("branch 16 normalized left mask",mask,"variables",nv,"clauses",len(cs),
          "blue-critical implications",ncrit,"seconds",round(seconds,1),flush=True)
    with Glucose4(bootstrap_with=cs,with_proof=True) as g:
        t=Timer(seconds,g.interrupt)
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
            ok,steps,h=rup(cs,g.prfile)
            print("left mask",mask,"RUP",ok,steps,h,flush=True)
            if ok: checked.append(mask)
        else:
            print("left mask",mask,"unresolved",flush=True)
print("new checked normalized left masks",checked,
      "remaining",sorted(live-set(checked)),flush=True)
```
