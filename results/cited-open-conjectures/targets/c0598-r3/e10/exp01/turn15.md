```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# (4,6), cap 9, no clean vertex on the four-shore. Vertex numbering:
# A=0..3, its private reps=4..7, extras=8..11, B=12..17,
# B's private reps=18..23. Only A-to-extra incidences and G[A]
# are specified. Do NOT assume the extras miss B or that B is independent.
start=monotonic()
def bits(m):
    while m:
        t=m&-m; yield t.bit_length()-1; m-=t
def match(xs):
    if not xs: yield (); return
    a,*tail=xs
    yield from match(tail)
    for b in tail:
        for t in match([x for x in tail if x!=b]): yield ((a,b),)+t
perms=list(permutations(range(4)))
cm=[[sum(1<<p[j] for j in bits(x)) for x in range(16)] for p in perms]
roots=[]
for row in combinations_with_replacement([x for x in range(1,16) if x.bit_count()<=2],4):
    if row!=min(tuple(sorted(v[x] for x in row)) for v in cm): continue
    col=[sum(1<<a for a in range(4) if row[a]>>j&1) for j in range(4)]
    colors=[1<<i for i in range(4)]+col+[0]*6
    seen=set()
    for mat in match([a for a,x in enumerate(row) if x.bit_count()==1]):
        ns=[0]*4
        for a,b in mat: ns[a]|=1<<b; ns[b]|=1<<a
        if not all(any(not (s|t)&(1<<a) and not (15&~((1<<a)|ns[a]|s|t))
                       for s,t in combinations(colors,2)) for a in range(4)): continue
        # Quotient matchings by every simultaneous anchor/column stabilizer.
        orb=[]
        for v in cm:
            for p in perms:
                if all(v[row[i]]==row[p[i]] for i in range(4)):
                    orb.append(tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in mat)))
        key=min(orb)
        if key not in seen: roots.append((row,key)); seen.add(key)
print("remaining marked four-shores modulo stabilizers",len(roots),flush=True)

n=24; A=range(4); B=range(12,18); O=tuple(range(4,12))+tuple(range(18,24))
ij=list(combinations(range(6),2))
E={e:k+1 for k,e in enumerate(combinations(range(n),2))}
def e(i,j): return E[min(i,j),max(i,j)]
def job(row,mat,seconds):
    fixed={}; C=[]; nv=len(E)
    def new():
        nonlocal nv
        nv+=1; return nv
    def add(ls):
        cs=[]
        for v in ls:
            if abs(v) in fixed:
                if fixed[abs(v)]==(v>0): return
            else: cs.append(v)
        C.append(cs)
    for a,b in combinations(A,2): fixed[e(a,b)]=(a,b) in mat
    for a,b in product(A,B): fixed[e(a,b)]=True
    for a,y in product(A,O):
        fixed[e(a,y)]=bool(y==4+a or (8<=y<12 and row[a]>>(y-8)&1))
    for b in B:
        for y in (*range(4,8),*range(18,24)): fixed[e(b,y)]=y==b+6
    C.extend([v if w else -v] for v,w in fixed.items())
    for y in range(8,12): add([e(a,y) for a in (*A,*B)])
    for i in range(n):
        vs=[e(i,j) for j in range(n) if i!=j]
        free=[v for v in vs if v not in fixed]
        k=9-sum(fixed.get(v,False) for v in vs)
        if k<0: return 'degree',0
        if k<len(free):
            card=CardEnc.atmost(free,k,top_id=nv,encoding=EncType.seqcounter)
            nv=card.nv; C.extend(card.clauses)
    # Opposite anchors permute jointly with their private vertices.
    for b in range(12,17):
        pref=[]
        for x,y in ([(e(b,j),e(b+1,j)) for j in range(8,12)]+
                    [(e(b+6,j),e(b+7,j)) for j in range(4,12)]):
            C.append(pref+[-x,y]); t=new()
            C.extend((pref+[x,y,t],pref+[-x,-y,t])); pref=[-t]
    color={y:sum(1<<a for a in A if fixed[e(a,y)]) for y in O}
    # For every private x, escape x-y-z. For EVERY b missing y,z, its
    # private rep must touch x,y,z (or belong to the path), by the P6
    # x_b-b-a-x-y-z. Include these consequences directly on the witness.
    for x in O:
        if color[x].bit_count()!=1: continue
        a=color[x].bit_length()-1
        need=sum(1<<t for t in A if t!=a and not fixed[e(a,t)])
        opts=[]
        for y,z in permutations(O,2):
            used=color[y]|color[z]
            if x in (y,z) or used&color[x] or need&~used: continue
            t=new(); opts.append(t)
            for v in (e(x,y),e(y,z),-e(x,z)): add([-t,v])
            bs=[]
            for b in B:
                s=b+6
                if s not in (x,y,z):
                    add([-t,e(b,y),e(b,z),e(x,s),e(y,s),e(z,s)])
                if fixed.get(e(b,y)) or fixed.get(e(b,z)): continue
                if e(b,y) in fixed and e(b,z) in fixed: bs=None
                elif bs is not None:
                    v=new(); bs.append(v); add([-v,-e(b,y)]); add([-v,-e(b,z)])
            if bs is not None: C.append([-t]+bs)
        add([e(x,b) for b in B]+opts)

    F=[0]*n; P=[0]*n
    for (i,j),v in E.items():
        if fixed.get(v) is True: F[i]|=1<<j; F[j]|=1<<i
        if fixed.get(v) is not False: P[i]|=1<<j; P[j]|=1<<i
    def cut(path):
        return tuple(sorted((1 if j-i>1 else -1)*e(path[i],path[j])
                     for i,j in ij if e(path[i],path[j]) not in fixed))
    cuts=set()
    def seed(path,can,cost,u):
        if len(path)==6:
            if path[0]<path[-1]: cuts.add(cut(path))
            return
        i=path[-1]
        for j in bits(can&(P[i] if cost<2 else F[i])):
            c=cost+int(not(F[i]>>j&1))
            v=u+int(not(F[i]>>j&1))+sum(e(k,j) not in fixed for k in path[:-1])
            if c==2 and v>6: continue
            seed(path+[j],can&~F[i]&~(1<<j),c,v)
    for i in range(n): seed([i],((1<<n)-1)^(1<<i),0,0)
    C.extend(cuts)
    def solve(S,until):
        models=0
        while monotonic()<until:
            S.conf_budget(600); ok=S.solve_limited()
            if ok is None: continue
            if not ok: return 'UNSAT',models
            pos={v for v in S.get_model() if v>0}
            adj=[0]*n; models+=1
            for (i,j),v in E.items():
                if v in pos: adj[i]|=1<<j; adj[j]|=1<<i
            batch=set()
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
    stop=min(start+270,monotonic()+seconds)
    with Solver(name='cadical195',bootstrap_with=C) as S:
        ans,k=solve(S,min(stop,monotonic()+0.9))
        if ans=='UNSAT': return 'local UNSAT',k
        C.clear()
        # A forced component cover is also an immediate contradiction
        # of the following postfixed-point constraints.
        K={(h,r):new() for h in range(n) for r in O}
        T={(h,r):new() for h in range(n) for r in O}
        for h in range(n):
            C.append([K[h,r] for r in O])
            for r in O:
                add([-K[h,r]]+([] if h==r else [-e(h,r)]))
                opts={b:[] for b in B}
                for s in O:
                    if s==r: w=K[h,s]
                    else:
                        w=new(); add([-w,K[h,s]]); add([-w,e(r,s)])
                    for b in B:
                        v=e(b,s)
                        if fixed.get(v) is True: continue
                        if v in fixed: z=w
                        else:
                            z=new(); C.extend(([-z,w],[-z,-v]))
                        opts[b].append((s,z))
                for a,b in product(A,B):
                    C.append([-T[h,r]]+[z for s,z in opts[b] if not color[s]&(1<<a)])
                for g in range(n): add([-K[g,r],T[h,r]]+([] if h==g else [-e(g,h)]))
        S.append_formula(C)
        ans,k2=solve(S,stop)
        if isinstance(ans,list):
            print("restricted survivor only",row,mat,ans,flush=True)
            return 'restricted survivor',k+k2
        return ('kernel UNSAT' if ans=='UNSAT' else ans),k+k2

tally=Counter(); visits=0; pending=[]
for row,mat in roots:
    ans,k=job(row,mat,4.0) if monotonic()<start+268 else ('not run',0)
    tally[ans]+=1; visits+=k
    if ans in ('budget','not run'): pending.append((row,mat))
print("root results",dict(tally),"model visits",visits,"unfinished",pending,flush=True)
```
