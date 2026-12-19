```python
from itertools import combinations as C, permutations, combinations_with_replacement as CW
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool

V=range(25)
P=list(C(V,2))
eid={q:i+1 for i,q in enumerate(P)}
def e(i,j): return eid[min(i,j),max(i,j)]
maps=[[sum(1<<p[i] for i in range(4) if m>>i&1) for m in range(16)]
      for p in permutations(range(4))]
ts=[]
for ss in [(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]:
    one=tuple(1<<i for i in range(4) for _ in range(ss[i]))
    S=set()
    for d in CW([m for m in range(1,16) if m.bit_count()>1],21-len(one)):
        if all(ss[i]+sum(m>>i&1 for m in d)==7 for i in range(4)):
            S.add(min(tuple(sorted(mp[m] for m in one+d)) for mp in maps))
    ts+=sorted(S)
assert len(ts)==18
live=[3,4,7,8,9,11,14,15,17]
lookup={tuple(sorted(mp[m] for m in ts[i])):i for i in live for mp in maps}

# If an avoider exists, it has a least-index template among ALL its
# full-degree red K4s. Restrict reroots to indices >= that minimum.
# An UNSAT for a minimum index does not by itself forbid that template
# in colourings with a smaller minimum.
def build(ti):
    t=(0,)*4+ts[ti]
    fixed={}
    for i,j in P:
        if i<4: fixed[e(i,j)]=j>=4 and bool(t[j]>>i&1)
        elif t[i]==t[j] and t[i].bit_count()==1: fixed[e(i,j)]=True
    p=IDPool(start_from=301); F=[]
    def simpl(q):
        if type(q) is bool: return q
        return (fixed[abs(q)]==(q>0)) if abs(q) in fixed else q
    def neg(q): return not q if type(q) is bool else -q
    def emit(ls):
        a=[]
        for q in ls:
            q=simpl(q)
            if q is True: return
            if q is not False: a.append(q)
        F.append(a)
    def bound(ls,k,guard=()):
        free=[]
        for q in ls:
            q=simpl(q)
            if type(q) is bool: k-=int(q)
            else: free.append(q)
        if k<0: emit(guard)
        elif k<len(free):
            for cl in CardEnc.atmost(free,k,vpool=p,encoding=EncType.seqcounter).clauses:
                emit(list(guard)+cl)
    excess=[]; delta=[]
    for i in V:
        es=[e(i,j) for j in V if i!=j]
        free=[z for z in es if z not in fixed]
        need=7-sum(fixed.get(z,False) for z in es)
        assert need>=0
        if not free:
            assert need==0
            delta.append(False); continue
        bound([-z for z in free],len(free)-need)
        with ITotalizer(lits=free,ubound=min(len(free),need+5),top_id=p.top) as tot:
            p.top=tot.top_id; F.extend(tot.cnf.clauses)
            excess.extend(tot.rhs[need:need+5])
            if len(tot.rhs)>need+5: emit([-tot.rhs[need+5]])
            d=tot.rhs[need] if len(tot.rhs)>need else False
        delta.append(d)
        if d is not False:
            bound([-z for z in free],len(free)-need-1,[-d])
    bound(excess,5)

    # Every regular candidate reached by changing one root must have an
    # allowed root type. Enumerate its *entire* blue-neighbour set, so that
    # outsiders in the same class are interchangeable but never consecutive.
    rowstats=Counter()
    for x in range(4,25):
        if t[x].bit_count()!=1: continue
        i=t[x].bit_length()-1
        free=[y for y in V if y!=x and e(x,y) not in fixed]
        yes={y for y in V if y!=x and fixed.get(e(x,y),False)}
        k=7-len(yes)
        roots=list(range(4)); roots[i]=x
        out=[y for y in V if y not in roots]
        old={y:(0 if y<4 else t[y]&~(1<<i)) for y in out}
        valid=set()
        for sub in C(free,k):
            B=yes.union(sub)
            sig=tuple(sorted(old[y]|(int(y in B)<<i) for y in out))
            dest=lookup.get(sig,-1)
            if dest>=ti:
                valid.add(frozenset(sub)); rowstats[dest]+=1
        # Both upward and downward propagation through a table of valid rows.
        sels=[]
        for sub in sorted(valid,key=lambda s:tuple(sorted(s))):
            q=p.id(); sels.append(q)
            for y in sub: emit([-q,e(x,y)])
        emit([delta[x]]+sels)
        for y in free:
            emit([delta[x],-e(x,y)]+[q for sub,q in
                 zip(sorted(valid,key=lambda s:tuple(sorted(s))),sels) if y in sub])
    # Regular red pairs have at most 11 common red neighbours. Any with
    # >=12 would have >=7 regular common red neighbours, hence a regular
    # red edge there, yielding one of the already excluded 12-side templates.
    for i,j in P:
        if fixed.get(e(i,j),False): continue
        both=[]
        for w in V:
            if w in (i,j): continue
            a,b=simpl(e(w,i)),simpl(e(w,j))
            if a is False or b is False: continue
            if a is True: both.append(b)
            elif b is True: both.append(a)
            else:
                q=p.id(); emit([-a,-b,q]); both.append(q)
        bound(both,2,[e(i,j),delta[i],delta[j]])
    for T in C(V,5): emit([e(i,j) for i,j in C(T,2)])
    # Every common-red neighbourhood of two original roots is triangle-free
    # and AP6-free, with local maximum red degree <=5.
    for i,j in C(range(4),2):
        A=[w for w in V if w not in (i,j) and not fixed[e(w,i)] and not fixed[e(w,j)]]
        assert len(A)<=11
        for w in A: bound([-e(w,r) for r in A if r!=w],5)
        es=[e(w,r) for w,r in C(A,2)]
        if len(A)==11: bound([-q for q in es],26)
        bound(es,4*len(A)-10)
    for i in range(4,24):
        j=i+1
        if t[i]!=t[j]: continue
        prev=[]
        for w in V:
            if w in (i,j): continue
            a,b=e(i,w),e(j,w)
            if a in fixed and b in fixed and fixed[a]==fixed[b]: continue
            q=p.id()
            for Q in (prev+[-a,b],prev+[a,b,q],prev+[-a,-b,q]): emit(Q)
            prev=[-q]
    return F,fixed,delta,rowstats

def timed(s,secs,ass=()):
    timer=Timer(secs,s.interrupt); timer.start()
    try: return s.solve_limited(assumptions=list(ass),expect_interrupt=True)
    finally: timer.cancel(); timer.join(); s.clear_interrupt()

def order(B,fixed,secs):
    p=IDPool(start_from=301)
    L={q:p.id() for q in range(1,301)}
    def lt(i,j): return L[e(i,j)] if i<j else -L[e(i,j)]
    F=[]
    for i,j,k in C(V,3):
        F.extend([[-lt(i,j),-lt(j,k),lt(i,k)],[lt(i,j),lt(j,k),-lt(i,k)]])
    R={(t,q):p.id() for q in B for t in (1,2,3)}
    for v in V:
        N=[w for w in V if w!=v and e(w,v) in B]
        for x,y in permutations(N,2):
            a,b=e(x,v),e(y,v)
            for t in (1,2,3,4):
                Q=[-lt(x,y),-lt(y,v)] if t%2 else [-lt(v,y),-lt(y,x)]
                if t>1: Q.append(-R[t-1,a])
                elif a not in fixed: Q.append(-a)
                if b not in fixed: Q.append(-b)
                if t<4: Q.append(R[t,b])
                F.append(Q)
    with Solver(name='g4',bootstrap_with=F) as s:
        ans=timed(s,secs,sorted(B-set(fixed)))
        if ans is False: return ans,[-q for q in (s.get_core() or [])]
        if ans is None: return ans,None
        m=set(s.get_model())
        return ans,sorted(V,key=lambda j:sum(lt(i,j) in m for i in V if i!=j))

def invalid_roots(ti,B,D,fixed,delta):
    # A bad K4 gives a clause blocking its four regular rows together,
    # regardless of all other edges. No auxiliary order is fixed.
    for U in C([v for v in V if D[v]==7],4):
        if any(e(a,b) in B for a,b in C(U,2)): continue
        sig=tuple(sorted(sum(1<<i for i,a in enumerate(U) if e(a,w) in B)
                         for w in V if w not in U))
        if lookup.get(sig,-1)>=ti: continue
        yield [delta[v] for v in U if delta[v] is not False]+[
            -e(v,w) for v in U for w in V if w not in U
            and e(v,w) in B and e(v,w) not in fixed]

start=monotonic(); stats={}
for j,ti in enumerate(reversed(live)):
    F,fixed,delta,rs=build(ti)
    end=monotonic()+max(.3,min(60,(267-(monotonic()-start))/(len(live)-j)))
    cnt=Counter()
    with Solver(name='g4',bootstrap_with=F) as s:
        while monotonic()<end:
            ans=timed(s,max(.1,end-monotonic()))
            if ans is not True:
                status='UNSAT' if ans is False else 'unknown'
                break
            pos=set(s.get_model())
            B={q for q in range(1,301) if fixed.get(q,q in pos)}
            D=[sum(e(v,w) in B for w in V if w!=v) for v in V]
            assert min(D)==7 and 88<=len(B)<=90
            cuts=list(invalid_roots(ti,B,D,fixed,delta))
            if cuts:
                s.append_formula(cuts); cnt['reroot cuts']+=len(cuts); continue
            ans,obj=order(B,fixed,max(.1,min(6,end-monotonic())))
            if ans is None: status='unknown order'; break
            if ans is False: s.add_clause(obj); cnt['order cuts']+=1; continue
            red={q for q,(u,v) in enumerate(P) if e(obj[u],obj[v]) not in B}
            R={P[q] for q in red}
            k5=sum(all(z in R for z in C(T,2)) for T in C(V,5))
            ap=sum(all(z not in R for z in ((a,f),(b,f),(b,h),(c,h),(c,d)))
                   for a,b,c,d,h,f in C(V,6))
            assert k5==ap==0
            print("WITNESS",hex(sum(1<<q for q in red)),len(red),max(24-d for d in D),k5,ap,flush=True)
            raise SystemExit
        else: status='unknown'
        stats[ti]=status
        print("minimum template",ti,"regular replacement row counts by destination",dict(sorted(rs.items())),
              "status",status,"cuts",dict(cnt),"conflicts",s.accum_stats()['conflicts'],flush=True)
print("minimum-template coverage",stats,"seconds",round(monotonic()-start,2))
```
