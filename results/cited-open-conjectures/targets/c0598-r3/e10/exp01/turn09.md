```python
from itertools import combinations, product, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# In the 2+1 block case, exploit both REQUIRED escape paths before solving
# any game states. Write u,v for the private reps of 0,1 and w,f for the
# private and extra reps of 2. If uv is present, u-v-s and v-u-t require
# distinct s,t in {w,f}. If uv is absent, at least one of w,f is a common
# neighbor of u,v. Split on the full graph on u,v,w,f up to swapping 0,1.
# Do NOT swap w,f: f can have additional B neighbors.
end=monotonic()+270
pairs4=list(combinations(range(4),2))
def unpack(sig):
    return {ij for k,ij in enumerate(pairs4) if sig>>k&1}
def swap(sig):
    perm=(1,0,2,3)
    es={tuple(sorted((perm[i],perm[j]))) for i,j in unpack(sig)}
    return sum(1<<k for k,ij in enumerate(pairs4) if ij in es)
def possible(sig):
    es=unpack(sig)
    def edge(i,j): return tuple(sorted((i,j))) in es
    return all(any(edge(i,y) and edge(y,z) and not edge(i,z)
                   for t in (2,3) for y,z in ((i^1,t),(t,i^1)))
               for i in (0,1))
sigs=[s for s in range(64) if possible(s) and s<=swap(s)]
print("escape signatures",sigs,flush=True)

def bits(m):
    while m:
        t=m&-m; yield t.bit_length()-1; m-=t

def job(q,sig,seconds):
    cap=q+2; d=3+q; n=24
    A=range(3); B=range(3,d); O=range(d,n); X=range(2*d,n)
    e,f=2*d,2*d+1
    V={ij:k+1 for k,ij in enumerate(combinations(range(n),2))}
    def E(i,j): return V[min(i,j),max(i,j)]
    fixed={}; C=[]; nv=len(V)
    def new():
        nonlocal nv
        nv+=1; return nv
    def add(ls):
        cl=[]
        for z in ls:
            if abs(z) in fixed:
                if fixed[abs(z)]==(z>0): return
            else: cl.append(z)
        C.append(cl)
    for i,j in combinations(A,2): fixed[E(i,j)]=False
    for a,b in product(A,B): fixed[E(a,b)]=True
    for a,r in product(range(d),range(d,2*d)): fixed[E(a,r)]=r==d+a
    for a,r in product(A,X): fixed[E(a,r)]=r==(e if a<2 else f)
    marks=[d,d+1,d+2,f]
    for k,(i,j) in enumerate(pairs4): fixed[E(marks[i],marks[j])]=bool(sig>>k&1)
    C.extend([v if w else -v] for v,w in fixed.items())
    for r in X: add([E(r,a) for a in range(d)])
    for i in range(n):
        vs=[E(i,j) for j in range(n) if i!=j]
        k=cap-sum(fixed.get(v,False) for v in vs)
        free=[v for v in vs if v not in fixed]
        if k<0: return 'degree',0
        if k<len(free):
            z=CardEnc.atmost(free,k,top_id=nv,encoding=EncType.seqcounter)
            nv=z.nv; C.extend(z.clauses)
    # Row sorting also includes the private B rep's edges to the marked
    # outside vertices. This remains a symmetry when B rows on X coincide.
    for b in range(3,d-1):
        col=[(E(b,r),E(b+1,r)) for r in X]
        col.extend((E(d+b,r),E(d+b+1,r)) for r in [*marks,e])
        pref=[]
        for x,y in col:
            C.append(pref+[-x,y]); t=new()
            C.extend((pref+[x,y,t],pref+[-x,-y,t])); pref=[-t]
    # The escape P3 for the mandatory private rep of 2 must hit both 0,1.
    # This includes the case where a single endpoint or middle hits both.
    color={r:sum(1<<a for a in A if fixed[E(a,r)]) for r in O}
    for a in A:
        for x in O:
            if color[x]!=1<<a: continue
            opts=[]
            for y,z in permutations(O,2):
                if x in (y,z) or color[y]|color[z] != 7^(1<<a): continue
                ls=[E(x,y),E(y,z),-E(x,z)]
                if any(abs(v) in fixed and fixed[abs(v)]!=(v>0) for v in ls): continue
                t=new(); opts.append(t)
                for v in ls: add([-t,v])
                bs=[]
                for b in B:
                    v,w=E(b,y),E(b,z)
                    if fixed.get(v) or fixed.get(w): continue
                    if v in fixed and w in fixed: bs=None; break
                    u=new(); bs.append(u); add([-u,-v]); add([-u,-w])
                if bs is not None: C.append([-t]+bs)
            add([E(x,b) for b in B]+opts)

    F=[0]*n; P=[0]*n
    for (i,j),v in V.items():
        if fixed.get(v) is not False: P[i]|=1<<j; P[j]|=1<<i
        if fixed.get(v) is True: F[i]|=1<<j; F[j]|=1<<i
    def cut(path):
        return tuple(sorted((1 if j-i>1 else -1)*E(path[i],path[j])
                            for i,j in combinations(range(6),2)
                            if E(path[i],path[j]) not in fixed))
    cuts=set()
    # Preload two-optional-edge paths as well when the resulting clause
    # is short. Work only with forced nonchords when extending the path.
    def seed(path,can,cost,unknown):
        if len(path)==6:
            if path[0]<path[-1]: cuts.add(cut(path))
            return
        i=path[-1]
        for j in bits(can&(F[i] if cost==2 else P[i])):
            c=cost+int(not(F[i]>>j&1))
            u=unknown+int(not(F[i]>>j&1))+sum(E(k,j) not in fixed for k in path[:-1])
            if c==2 and u>6: continue
            seed(path+[j],can&~F[i]&~(1<<j),c,u)
    for i in range(n): seed([i],((1<<n)-1)^(1<<i),0,0)
    if () in cuts: return 'forced P6',0
    C.extend(cuts)
    # First ask whether the marked escape paths extend even without a
    # kernel. This is a relaxation, so UNSAT here is already conclusive.
    def run(S,until):
        models=0
        while monotonic()<until:
            S.conf_budget(1000)
            ok=S.solve_limited()
            if ok is None: continue
            if not ok: return 'UNSAT',models
            pos={v for v in S.get_model() if v>0}
            adj=[0]*n
            for (i,j),v in V.items():
                if v in pos: adj[i]|=1<<j; adj[j]|=1<<i
            batch=set(); models+=1
            def walk(path,can):
                if len(path)==6:
                    if path[0]<path[-1]: batch.add(cut(path))
                    return
                nbr=adj[path[-1]]
                for j in bits(can&nbr):
                    walk(path+[j],can&~nbr)
                    if len(batch)>=350: break
            for i in range(n):
                walk([i],((1<<n)-1)^(1<<i))
                if len(batch)>=350: break
            if not batch: return adj,models
            for cl in batch: S.add_clause(cl)
        return 'budget',models
    stop=min(end,monotonic()+seconds)
    with Solver(name='cadical195',bootstrap_with=C) as S:
        ans,k=run(S,min(stop,monotonic()+1.0))
        if ans=='UNSAT': return 'UNSAT before kernel',k
        C.clear()
        # A SAT model of this stage need not evade even one guard; proceed
        # with the exact restricted kernel, keeping all learned P6 clauses.
        K={(h,r):new() for h in range(n) for r in O}
        T={(h,r):new() for h in range(n) for r in O}
        for h in range(n):
            C.append([K[h,r] for r in O])
            for r in O:
                add([-K[h,r]]+([] if h==r else [-E(h,r)]))
                opts={b:[] for b in B}
                for s in O:
                    if s==r: w=K[h,s]
                    else:
                        v=E(r,s)
                        if fixed.get(v) is False: continue
                        if fixed.get(v) is True: w=K[h,s]
                        else:
                            w=new(); C.extend(([-w,v],[-w,K[h,s]]))
                    for b in B:
                        v=E(b,s)
                        if fixed.get(v) is True: continue
                        if v in fixed: t=w
                        else:
                            t=new(); C.extend(([-t,w],[-t,-v]))
                        opts[b].append((s,t))
                for a,b in product(A,B):
                    C.append([-T[h,r]]+[t for s,t in opts[b] if not color[s]&(1<<a)])
                for g in range(n):
                    add([-K[g,r],T[h,r]]+([] if g==h else [-E(g,h)]))
        S.append_formula(C)
        ans,k2=run(S,stop)
        if isinstance(ans,list):
            print("restricted survivor only",q,sig,ans,flush=True)
            return 'restricted survivor',k+k2
        return ans,k+k2

# Interleave caps and bound the whole batch. A budget exit is unresolved.
tally={q:Counter() for q in (5,6,7)}
pending={q:[] for q in tally}
for sig in sigs:
    for q in (7,6,5):
        if monotonic()>end: ans,k='not run',0
        else: ans,k=job(q,sig,4.0)
        tally[q][ans]+=1
        if ans in ('budget','not run'): pending[q].append(sig)
        print((q+2,3,q,sig),ans,k,flush=True)
print("totals",{q:dict(c) for q,c in tally.items()},"pending",pending)
```
