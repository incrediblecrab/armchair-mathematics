```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Resolve the 3-vertex shore opposite cap-2 anchors. In the only case
# not already removed by a clean anchor, each of the three colors occurs
# twice, the shore is independent, and the extra occurrences form blocks.
# If all three are in one block, the private reps x0,x1,x2 would EACH
# have to be an endpoint of an induced P3 on those same three vertices.
print("P3 graphs on three reps with all three required endpoints:",
      sum(all(sum(flags[j] for j,e in enumerate(combinations(range(3),2)) if a in e)==1
              for a in range(3)) and sum(flags)==2 for flags in product((0,1),repeat=3)))

deadline=monotonic()+274
def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m-=t

def job(q,blocks,seconds):
    n=24; cap=q+2; d=3+q
    A=range(3); B=range(3,d); O=range(d,n); extras=range(2*d,n)
    E={e:i+1 for i,e in enumerate(combinations(range(n),2))}
    def e(i,j): return E[min(i,j),max(i,j)]
    fixed={}; F=[]; top=len(E)
    def new():
        nonlocal top
        top+=1
        return top
    def add(ls):
        c=[]
        for z in ls:
            if abs(z) in fixed:
                if fixed[abs(z)]==(z>0): return
            else: c.append(z)
        F.append(c)
    def fix(i,j,b): fixed[e(i,j)]=bool(b)
    for i,j in combinations(A,2): fix(i,j,0)
    for a,b in product(A,B): fix(a,b,1)
    for a,x in product(range(d),range(d,2*d)): fix(a,x,x==d+a)
    for a,x in product(A,extras):
        g=x-2*d
        fix(a,x,g<len(blocks) and a in blocks[g])
    F.extend([v if b else -v] for v,b in fixed.items())
    for x in extras: add([e(x,a) for a in range(d)])
    for i in range(n):
        vs=[e(i,j) for j in range(n) if i!=j]
        room=cap-sum(fixed.get(v,False) for v in vs)
        free=[v for v in vs if v not in fixed]
        if room<0: return 'degree',0,0
        if room<len(free):
            c=CardEnc.atmost(free,room,top_id=top,encoding=EncType.seqcounter)
            top=c.nv; F.extend(c.clauses)
    # First check whether the entire possible outside region can already
    # be covered by forced threats. No assumptions about its connectivity.
    for a,b,h in product(A,B,range(n)):
        if all(r==h or any(fixed.get(e(i,r),False) for i in (a,b,h)) for r in O):
            return 'forced cover',0,0
    # Lexicographically order the B-to-extra rows. The B private reps
    # follow their anchor permutations.
    for b in range(3,d-1):
        pref=[]
        for x in extras:
            v,w=e(b,x),e(b+1,x)
            F.append(pref+[-v,w])
            u=new()
            F.extend((pref+[v,w,u],pref+[-v,-w,u]))
            pref=[-u]

    color={r:sum(1<<a for a in A if fixed[e(a,r)]) for r in O}
    # For ANY vertex x private to a, the escape from N[x] requires an
    # induced x-y-z with y,z missing a and some b, together hitting
    # BOTH other A colors. Include extra vertices when they are private.
    for a in A:
        for x in O:
            if color[x]!=1<<a: continue
            if any(fixed.get(e(x,b)) is True for b in B): continue
            ws=[]
            for y,z in product(O,repeat=2):
                if x in (y,z) or y==z or (color[y]|color[z])!=7^(1<<a): continue
                w=new(); ws.append(w)
                for lit in (e(x,y),e(y,z),-e(x,z)): add([-w,lit])
                bs=[]
                for b in B:
                    t,u=e(b,y),e(b,z)
                    if fixed.get(t) or fixed.get(u): continue
                    if t in fixed and u in fixed: bs=None; break
                    v=new(); bs.append(v)
                    add([-v,-t]); add([-v,-u])
                if bs is not None: F.append([-w]+bs)
            add([e(x,b) for b in B]+ws)

    # All induced-P6 exclusions with at most one optional path edge.
    fixedN=[0]*n; possible=[0]*n
    for (i,j),v in E.items():
        if fixed.get(v) is not False:
            possible[i]|=1<<j; possible[j]|=1<<i
        if fixed.get(v) is True:
            fixedN[i]|=1<<j; fixedN[j]|=1<<i
    def cut(P):
        return tuple(sorted((1 if j-i>1 else -1)*e(P[i],P[j])
                            for i,j in combinations(range(6),2) if e(P[i],P[j]) not in fixed))
    cuts=set()
    def seed(P,can,spent):
        if len(P)==6:
            if P[0]<P[-1]: cuts.add(cut(P))
            return
        i=P[-1]
        for j in bits(can&(fixedN[i] if spent else possible[i])):
            seed(P+[j],can&~fixedN[i]&~(1<<j),spent or not (fixedN[i]>>j&1))
    for i in range(n): seed([i],((1<<n)-1)^(1<<i),False)
    F.extend(cuts)

    K={(h,r):new() for h in range(n) for r in O}
    T={(h,r):new() for h in range(n) for r in O}
    for h in range(n):
        F.append([K[h,r] for r in O])
        for r in O:
            add([-K[h,r]]+([] if h==r else [-e(h,r)]))
            safe={b:[] for b in B}
            for s in O:
                if s==r: w=K[h,s]
                else:
                    w=new()
                    F.extend(([-w,K[h,s]],[-w,e(r,s)]))
                for b in B:
                    v=e(b,s)
                    if fixed.get(v) is True: continue
                    if v in fixed: u=w
                    else:
                        u=new(); F.extend(([-u,w],[-u,-v]))
                    safe[b].append((s,u))
            for a,b in product(A,B):
                F.append([-T[h,r]]+[w for s,w in safe[b] if not color[s]&(1<<a)])
            for g in range(n):
                add([-K[g,r],T[h,r]]+([] if g==h else [-e(h,g)]))
    visits=0
    with Solver(name='g4',bootstrap_with=F) as S:
        stop=min(deadline,monotonic()+seconds)
        while monotonic()<stop:
            S.conf_budget(1800)
            ok=S.solve_limited()
            if ok is None: continue
            if not ok: return 'UNSAT',visits,len(cuts)
            pos=set(z for z in S.get_model() if z>0)
            adj=[0]*n
            for (i,j),v in E.items():
                if v in pos:
                    adj[i]|=1<<j; adj[j]|=1<<i
            batch=set(); visits+=1
            def walk(P,can):
                if len(P)==6:
                    if P[0]<P[-1]: batch.add(cut(P))
                    return
                nbr=adj[P[-1]]
                for i in bits(can&nbr):
                    walk(P+[i],can&~nbr)
                    if len(batch)>=350: break
            for i in range(n):
                walk([i],((1<<n)-1)^(1<<i))
                if len(batch)>=350: break
            if not batch:
                print("P6-free restricted survivor (needs unrestricted test)",adj,flush=True)
                return 'survivor',visits,len(cuts)
            assert cuts.isdisjoint(batch)
            for c in batch: S.add_clause(c)
            cuts.update(batch)
    return 'budget',visits,len(cuts)

for q in (7,6,5):
    for blocks in (((0,1),(2,)),((0,),(1,),(2,))):
        print("degree cap",q+2,"sides",(3,q),"blocks",blocks,
              job(q,blocks,42) if monotonic()<deadline else 'not run',flush=True)
```
