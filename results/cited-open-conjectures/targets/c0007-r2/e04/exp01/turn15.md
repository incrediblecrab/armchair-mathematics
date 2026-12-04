```python
from itertools import combinations as C, permutations
from collections import Counter, defaultdict
from functools import cache
from time import monotonic
from threading import Timer
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Check every simultaneous two-root replacement, not just replacements
# of a single root. For a retained root pair c,d, partition the other 23
# vertices by their two blue-incidence bits. In each part, two candidate
# roots x,y are fully described by their two blue row sums and intersection
# size. These 12 counts reconstruct all 21 outsider masks exactly.
ts = {
    3:"111122223444458888acf", 4:"111122223444458888ade",
    7:"111122223444458889ace", 8:"11112222344445888aacd",
    9:"111122223444478889acc", 11:"11112222344445889aacc",
    14:"11112222344455888aacc", 15:"111122223444568889acc",
    17:"111122224445568889aac"
}
ts={i:tuple(int(c,16) for c in s) for i,s in ts.items()}
V=range(25)
P=list(C(V,2))
eid={q:i+1 for i,q in enumerate(P)}
def e(i,j): return eid[min(i,j),max(i,j)]

images={}
for ti,t in ts.items():
    for perm in permutations(range(4)):
        mp=[sum(1<<perm[j] for j in range(4) if m>>j&1) for m in range(16)]
        images[tuple(sorted(mp[m] for m in t))]=ti
patterns=defaultdict(set)
for t,ti in images.items():
    h=tuple(sum((m&3)==a for m in t)+2*(a==0) for a in range(4))
    x=tuple(sum((m&3)==a and bool(m&4) for m in t) for a in range(4))
    y=tuple(sum((m&3)==a and bool(m&8) for m in t) for a in range(4))
    z=tuple(sum((m&3)==a and (m&12)==12 for m in t) for a in range(4))
    patterns[h].add((ti,x,y,z))

def build(ti):
    t=(0,)*4+ts[ti]
    fixed={}
    for i,j in P:
        if i<4: fixed[e(i,j)]=j>=4 and bool(t[j]>>i&1)
        elif t[i]==t[j] and t[i].bit_count()==1: fixed[e(i,j)]=True
    pool=IDPool(start_from=301); F=[]
    def clean(q):
        if type(q) is bool: return q
        return (fixed[abs(q)]==(q>0)) if abs(q) in fixed else q
    def neg(q): return not q if type(q) is bool else -q
    def emit(ls):
        a=[]
        for q in ls:
            q=clean(q)
            if q is True: return
            if q is not False: a.append(q)
        F.append(a)
    def atleast_one(ls):
        ls=[clean(q) for q in ls]
        if any(q is True for q in ls): return True
        a=tuple(sorted({q for q in ls if q is not False}))
        return gate(a)
    @cache
    def gate(a):
        if not a: return False
        if len(a)==1: return a[0]
        if any(-q in a for q in a): return True
        z=pool.id(); F.append([-z,*a])
        F.extend([[z,-q] for q in a])
        return z
    def allof(ls): return neg(atleast_one(neg(clean(q)) for q in ls))
    def threshold(ls,k):
        ls=[clean(q) for q in ls]
        base=sum(q is True for q in ls)
        return (base,thresh(tuple(sorted(q for q in ls if type(q)!=bool)),max(0,k-base)))
    @cache
    def thresh(ls,k):
        T=[True]+[False]*min(k,len(ls))
        for i,q in enumerate(ls):
            for j in range(min(i+1,len(T)-1),0,-1):
                T[j]=atleast_one([T[j],allof([q,T[j-1]])])
        return tuple(T)
    def ge(th,k):
        b,T=th
        return True if k<=b else T[k-b] if k-b<len(T) else False
    def eq(th,k): return allof([ge(th,k),neg(ge(th,k+1))])
    def atmost(ls,k):
        ls=[clean(q) for q in ls]
        k-=sum(q is True for q in ls)
        free=[q for q in ls if type(q)!=bool]
        if k<0: F.append([])
        elif k<len(free):
            F.extend(CardEnc.atmost(free,k,vpool=pool,encoding=EncType.seqcounter).clauses)

    nonreg=[]; units=[]
    for i in V:
        D=threshold([e(i,j) for j in V if j!=i],13)
        emit([ge(D,7)]); emit([neg(ge(D,13))])
        nonreg.append(ge(D,8))
        units.extend(ge(D,k) for k in range(8,13))
    atmost(units,5)
    for T in C(V,5): emit([e(i,j) for i,j in C(T,2)])

    tables=rows=0
    for c,d in C(range(4),2):
        groups=tuple(tuple(w for w in V if w not in (c,d) and
                     int(fixed[e(c,w)])+2*int(fixed[e(d,w)])==a) for a in range(4))
        h=tuple(map(len,groups)); X=groups[0]
        rel=sorted((x,y,z) for k,x,y,z in patterns[h] if k>=ti)
        assert rel
        signatures=sorted({x for x,y,z in rel})
        row={}
        for i in X:
            T=[threshold([e(i,w) for w in A if i!=w],max(s[a] for s in signatures)+1)
               for a,A in enumerate(groups)]
            for s in signatures:
                row[i,s]=allof(eq(T[a],s[a]) for a in range(4))
            # If no regular red neighbour exists in X this vertex need
            # not have a supported row. Encode the implication per pair.
        for i,j in C(X,2):
            if fixed.get(e(i,j),False): continue
            guard=[nonreg[i],nonreg[j],e(i,j)]
            if any(clean(q) is True for q in guard): continue
            candidates=[(x,y,z) for x,y,z in rel if
                        row[i,x] is not False and row[j,y] is not False]
            if not candidates:
                emit(guard); continue
            cols=[]
            for a,A in enumerate(groups):
                T=threshold([allof([e(i,w),e(j,w)]) for w in A if w not in (i,j)],
                            1+max(z[a] for x,y,z in candidates))
                cols.append({k:eq(T,k) for k in {z[a] for x,y,z in candidates}})
            options=[]
            for x,y,z in candidates:
                q=allof([row[i,x],row[j,y],*(cols[a][z[a]] for a in range(4))])
                if q is not False: options.append(q)
            emit(guard+options)
            tables+=1; rows+=len(options)
        for i in X: atmost([-e(i,w) for w in X if w!=i],5)
        es=[e(i,j) for i,j in C(X,2)]
        if len(X)==11: atmost([-q for q in es],26)
        atmost(es,4*len(X)-10)

    for i in range(4,24):
        j=i+1
        if t[i]!=t[j]: continue
        prev=[]
        for w in V:
            if w in (i,j): continue
            a,b=e(i,w),e(j,w)
            if a in fixed and b in fixed and fixed[a]==fixed[b]: continue
            q=pool.id()
            for Q in (prev+[-a,b],prev+[a,b,q],prev+[-a,-b,q]): emit(Q)
            prev=[-q]
    gate.cache_clear(); thresh.cache_clear()
    return F,fixed,nonreg,tables,rows

def timed(s,secs,ass=()):
    timer=Timer(secs,s.interrupt); timer.start()
    try: return s.solve_limited(assumptions=list(ass),expect_interrupt=True)
    finally: timer.cancel(); timer.join(); s.clear_interrupt()

def order(B,secs):
    p=IDPool(start_from=301); L={q:p.id() for q in range(1,301)}
    def lt(i,j): return L[e(i,j)] if i<j else -L[e(i,j)]
    F=[]
    for i,j,k in C(V,3):
        F.extend([[-lt(i,j),-lt(j,k),lt(i,k)],[lt(i,j),lt(j,k),-lt(i,k)]])
    R={(t,q):p.id() for t in (1,2,3) for q in B}
    for v in V:
        N=[w for w in V if w!=v and e(w,v) in B]
        for x,y in permutations(N,2):
            a,b=e(x,v),e(y,v)
            for t in (1,2,3,4):
                Q=[-lt(x,y),-lt(y,v)] if t%2 else [-lt(v,y),-lt(y,x)]
                Q += [-a if t==1 else -R[t-1,a],-b]
                if t<4: Q.append(R[t,b])
                F.append(Q)
    with Solver(name='g4',bootstrap_with=F) as s:
        ans=timed(s,secs,sorted(B))
        if ans is False: return ans,[-q for q in (s.get_core() or [])]
        if ans is None: return ans,None
        m=set(s.get_model())
        return ans,sorted(V,key=lambda j:sum(lt(i,j) in m for i in V if i!=j))

def reroot_cuts(ti,B,D,fixed,delta):
    for U in C([v for v in V if D[v]==7],4):
        if any(e(i,j) in B for i,j in C(U,2)): continue
        sig=tuple(sorted(sum(1<<k for k,i in enumerate(U) if e(i,w) in B)
                         for w in V if w not in U))
        if images.get(sig,-1)>=ti: continue
        # The static tables handle all K4s retaining >=2 original roots.
        assert sum(v<4 for v in U)<2
        yield [delta[v] for v in U if delta[v] is not False]+[
            -e(i,w) for i in U for w in V if w not in U and e(i,w) in B and e(i,w) not in fixed]

start=monotonic(); todo=sorted(ts,reverse=True); results={}
for j,ti in enumerate(todo):
    F,fixed,delta,nt,nr=build(ti)
    end=monotonic()+max(.25,min(65,(268-(monotonic()-start))/(len(todo)-j)))
    stats=Counter()
    with Solver(name='g4',bootstrap_with=F) as s:
        while monotonic()<end:
            ans=timed(s,max(.1,end-monotonic()))
            if ans is not True:
                label='UNSAT' if ans is False else 'unknown'; break
            pos=set(s.get_model())
            B={q for q in range(1,301) if fixed.get(q,q in pos)}
            D=[sum(e(i,w) in B for w in V if w!=i) for i in V]
            assert min(D)==7 and 88<=len(B)<=90
            cuts=list(reroot_cuts(ti,B,D,fixed,delta))
            if cuts: s.append_formula(cuts); stats['other K4 cuts']+=len(cuts); continue
            ans,obj=order(B,max(.1,min(5,end-monotonic())))
            if ans is None: label='unknown order'; break
            if ans is False:
                s.add_clause([q for q in obj if -q not in fixed]); stats['order cuts']+=1; continue
            R={z for z in P if e(obj[z[0]],obj[z[1]]) not in B}
            k5=sum(all(z in R for z in C(T,2)) for T in C(V,5))
            ap=sum(all(z not in R for z in ((a,f),(b,f),(b,g),(c,g),(c,d)))
                   for a,b,c,d,g,f in C(V,6))
            assert k5==ap==0
            print("WITNESS",hex(sum(1<<k for k,z in enumerate(P) if z in R)),
                  "red",len(R),"max red degree",24-min(D),"K5",k5,"AP6",ap,flush=True)
            raise SystemExit
        else: label='unknown'
        results[ti]=label
        print("minimum template",ti,"two-exchange tables",nt,"supported table entries",nr,
              "result",label,"cuts",dict(stats),"conflicts",s.accum_stats()['conflicts'],flush=True)
print("coverage",results,"seconds",round(monotonic()-start,2))
```
