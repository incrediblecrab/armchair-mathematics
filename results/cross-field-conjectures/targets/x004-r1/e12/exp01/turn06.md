```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import ctypes as C, ctypes.util, random, time, re
from pysat.solvers import Cadical195

M=12
I=tuple(range(M))
def swap(p,k): return p[:k]+(p[k+1],p[k])+p[k+2:]
@lru_cache(None)
def words(n):
    ans=[]
    for d in range(1,n//2+1):
        for gaps in product((1,2),repeat=d-1):
            cuts=[0]
            for g in gaps: cuts.append(cuts[-1]+g)
            for w in product(cuts,repeat=n):
                if any(w.count(k)<2 for k in cuts): continue
                p=[I]
                for k in w: p.append(swap(p[-1],k))
                if p[-1]==I: ans.append((w,p))
    return ans
def candidates(n):
    schedules=set()
    for ix in combinations(range(10),n):
        s=tuple(int(t not in ix) for t in range(10))
        schedules.add(min(s[k:]+s[:k] for k in range(10)))
    out={}
    for s in sorted(schedules):
        ix=[[s[:t].count(i) for t in range(11)] for i in (0,1)]
        def fit(i,p):
            for t in range(10):
                for h in range(t+2,11):
                    if ix[i][h]-ix[i][t]!=h-t: continue
                    a,b=p[ix[i][t]],p[ix[i][h]]
                    diff=[k for k in I if a[k]!=b[k]]
                    if not diff or (len(diff)==2 and diff[1]==diff[0]+1): return False
            return True
        A=[(w,p) for w,p in words(n) if fit(0,p)]
        B=[(w,p) for w,p in words(10-n) if fit(1,p)]
        jobs=[]
        for a,p in A:
            for b,q in B:
                if all(len(set(w))==max(w)+1 for w in (a,b)): continue
                if len({(p[x],q[y]) for x,y in zip(ix[0][:-1],ix[1][:-1])})==10:
                    jobs.append((a,b))
        if jobs: out[s]=jobs
    return out

lib=C.CDLL(ctypes.util.find_library("z3"))
def sig(n,rest,*args):
    f=getattr(lib,n);f.argtypes=list(args);f.restype=rest;return f
ptr=C.c_void_p
mkc=sig("Z3_mk_config",ptr)
ctx=sig("Z3_mk_context",ptr,ptr)
delc=sig("Z3_del_config",None,ptr)
delctx=sig("Z3_del_context",None,ptr)
ev=sig("Z3_eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
def weights(rows):
    cfg=mkc();z=ctx(cfg);delc(cfg)
    try:
        g=["(set-option :produce-models true)"]
        for j in I: g+=["(declare-const u%d Int)"%j,"(assert (>= u%d 0))"%j]
        g+=["(assert (distinct "+" ".join("u%d"%j for j in I)+"))"]
        for plus,minus,strict in set(rows):
            def summ(B): return "(+ 0 "+" ".join("u%d"%j for j in I if B>>j&1)+")"
            g+=["(assert (%s %s %s))"%(">" if strict else ">=",summ(plus),summ(minus))]
        res=ev(z,("\n".join(g)+"\n(check-sat)").encode()).strip()
        if res==b"unsat":return None
        assert res==b"sat",res
        v=ev(z,("(get-value ("+" ".join("u%d"%j for j in I)+"))").encode())
        tab={int(a):int(b) for a,b in re.findall(rb"\(u(\d+)\s+(\d+)\)",v)}
        return tuple(tab[j] for j in I)
    finally:delctx(z)

def rr(p,q):
    used=own=0
    for t in I:
        a=next(x for x in (p,q)[t%2] if not used>>x&1)
        used|=1<<a
        if not t%2: own|=1<<a
    return own

def run(s,w):
    perms=[[I],[I]]
    cuts=[];ix=[0,0]
    for i in s:
        k=w[i][ix[i]];ix[i]+=1;cuts.append(k)
        for j in (0,1):perms[j].append(swap(perms[j][-1],k) if j==i else perms[j][-1])
    assert perms[0][-1]==perms[1][-1]==I
    assert len(set(zip(perms[0][:-1],perms[1][:-1])))==10
    nv=0;cnf=[]
    def var():
        nonlocal nv
        nv+=1;return nv
    T=var();cnf.append([T])
    def add(*xs):
        if T in xs or any(-a in xs for a in xs):return
        cnf.append([a for a in xs if a!=-T])
    def both(a,b):
        x=var();add(-x,a);add(-x,b);add(x,-a,-b);return x
    def xor(a,b):
        x=var();add(-x,a,b);add(-x,-a,-b);add(x,-a,b);add(x,a,-b);return x
    X=[[var() for _ in I] for _ in I]
    for row in X+list(zip(*X)):
        add(*row)
        for a,b in combinations(row,2):add(-a,-b)
    own=[[[var() for j in I] for t in range(10)] for i in (0,1)]
    for t in range(10):
        H=[]
        for i in (0,1):
            h={};previous=[T]+[-T]*7
            for j in perms[i][t]:
                h[j]=previous
                a=own[i][t][j]
                cur=[T]
                for k in range(1,8):
                    if k==7:x=-T
                    else:x=var()
                    # x <=> previous[k] or (a and previous[k-1])
                    add(-previous[k],x);add(-a,-previous[k-1],x)
                    add(-x,previous[k],a);add(-x,previous[k],previous[k-1])
                    cur.append(x)
                previous=cur
            add(previous[6]);H.append(h)
        for a in I:
            A=own[0][t][a]
            for b in I:
                x=X[a][b]; B=own[1][t][b]
                add(-x,-A,-B);add(-x,A,B)
                # If agent 1 owns x, count_1_before <= count_2_before.
                # Otherwise count_2_before < count_1_before.
                for k in range(1,7):add(-x,-A,-H[0][a][k],H[1][b][k])
                for k in range(7):add(-x,-B,-H[1][b][k],H[0][a][k+1])
    plus={};minus={}
    for t,i in enumerate(s):
        u=(t+1)%10;k=cuts[t];old,new=own[i][t],own[i][u]
        a,b=perms[i][t][k:k+2]
        add(old[a]);add(new[b])
        for j in perms[i][t][:k]:add(-old[j],new[j]);add(old[j],-new[j])
        plus[t]=[both(new[j],-old[j]) for j in I]
        minus[t]=[both(old[j],-new[j]) for j in I]
        add(*plus[t])
    for t,u in combinations(range(10),2):
        if s[t]==s[u]:
            add(*(xor(a,b) for left,right in ((plus[t],minus[u]),(minus[t],plus[u]))
                  for a,b in zip(left,right)))
    models=0;start=time.monotonic()
    with Cadical195(bootstrap_with=cnf) as sol:
        while True:
            budget=3500-sol.accum_stats()["conflicts"]
            if budget<=0 or time.monotonic()-start>2.1:return "open",models
            sol.conf_budget(budget)
            ok=sol.solve_limited()
            if ok is None:return "open",models
            if not ok:return "UNSAT",models
            model=set(sol.get_model());models+=1
            q=tuple(next(a for a in I if X[a][b] in model) for b in I)
            profiles=[(perms[0][t],tuple(q[j] for j in perms[1][t])) for t in range(10)]
            alloc=[rr(*P) for P in profiles]
            for t,P in enumerate(profiles):
                assert alloc[t]==sum(1<<j for j in I if own[0][t][j] in model)
                assert (4095^alloc[t])==sum(1<<q[j] for j in I if own[1][t][j] in model)
            rows=[[],[]]
            for t,i in enumerate(s):
                x,y=alloc[t],alloc[(t+1)%10]
                if i:x,y=y,x
                rows[i].append((y&~x,x&~y,True))
            bad=False
            for i in (0,1):
                if weights(rows[i]) is None:
                    # Same signed gains for this mover are impossible at any placement.
                    lits=[]
                    for t in range(10):
                        if s[t]==i:
                            for v in plus[t]+minus[t]:lits.append(-v if v in model else v)
                    sol.add_clause(lits);bad=True;break
            if bad:continue
            for t,i in enumerate(s):
                P=profiles[t];y=alloc[(t+1)%10]
                for k in range(11):
                    R=list(P);R[i]=swap(P[i],k);x=rr(*R)
                    a,b=(y,x) if i==0 else (x,y)
                    rows[i].append((a&~b,b&~a,False))
            U=[weights(r) for r in rows]
            if None not in U:
                print("LOOP ONLY",s,w,q,U,alloc,flush=True)
                return "requires-prefix",models
            sol.add_clause([-X[q[b]][b] for b in I])

rng=random.Random(315128046)
stats=Counter()
for n in (2,4):
    pool=candidates(n);ss=list(pool)
    for v in pool.values():rng.shuffle(v)
    for h in range(20):
        s=ss[h%len(ss)]
        a,b=pool[s].pop()
        # The integer words are cuts of the actual 12-position reports.
        offs=(rng.randrange(3),rng.randrange(3))
        w=tuple(tuple(k+o for k in v) for v,o in zip((a,b),offs))
        results=[]
        for rev in (0,1):
            sch=tuple(i^rev for i in s)
            status,count=run(sch,w[::-1] if rev else w)
            stats[n,rev,status]+=1
            results.append((status,count))
        print("shard",n,h,"".join(map(str,s)),w,results,flush=True)
print("TOTAL",sorted(stats.items()))
```
