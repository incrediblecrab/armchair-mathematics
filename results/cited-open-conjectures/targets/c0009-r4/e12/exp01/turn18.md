```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# All 16 remaining internal-cut splits for the low/low 29-gap.
# Reflect the outside-exception cases: Z now sees A and misses B.
# Physical order is merge(LX,LY), B, E, A, early seats. Only the
# first merge is unknown. The early seats have unknown contact types,
# so neither Z nor the possible single early X is pinned by its label.
start = monotonic()
cases = ([(True,0,y,0) for y in range(5,10)] +
         [(False,0,y,0) for y in range(6,11)] +
         [(True,1,y,2) for y in range(7,10)] +
         [(False,1,y,2) for y in range(8,11)])

def run(inside,p,y,slack,stop):
    nx,ny = 14,14 if inside else 15
    lx = list(range(nx-p))
    ly = list(range(len(lx),len(lx)+ny-y))
    B = len(lx)+len(ly)
    E = list(range(B+1,B+10))
    A = B+10
    early = list(range(A+1,40))
    assert len(early)==p+y+int(inside)
    suffix = [B]+E+[A]+early
    chains = [lx,ly,suffix]
    J = early+lx+ly
    vs = list(range(40))
    pairs = list(combinations(vs,2))
    pool,f = IDPool(),[]
    def v(*k): return pool.id(k)
    def x(i,j): return v("blue",min(i,j),max(i,j))
    def neg(t): return not t if type(t) is bool else -t
    def emit(*ls):
        if not any(t is True for t in ls):
            f.append([t for t in ls if t is not False])
    def card(ls,k,low=False):
        ls=list(ls)
        if (low and k<=0) or (not low and k>=len(ls)): return
        if (low and k>len(ls)) or (not low and k<0):
            f.append([]); return
        if (low and k==len(ls)) or (not low and k==0):
            f.extend([[t if low else -t] for t in ls]); return
        op=CardEnc.atleast if low else CardEnc.atmost
        f.extend(op(lits=ls,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def exact(ls,k):
        ls=list(ls); card(ls,k); card(ls,k,True)
    def OR(key,ls):
        ls=list(ls); t=v(*key)
        emit(-t,*ls)
        for u in ls: emit(neg(u),t)
        return t
    def AND(key,ls):
        ls=list(ls); t=v(*key)
        for u in ls: emit(-t,u)
        emit(t,*(neg(u) for u in ls))
        return t
    def before(i,j):
        if i in lx and j in ly: return v("before",i,j)
        if i in ly and j in lx: return -v("before",j,i)
        return i<j
    def circ(i,j): # both in J
        return i in early if (i in early)!=(j in early) else before(i,j)
    for k,i in enumerate(lx):
        for h,j in enumerate(ly):
            q=before(i,j)
            if k: emit(-q,before(lx[k-1],j))
            if h+1<len(ly): emit(-q,before(i,ly[h+1]))

    emit(x(A,B))
    for arr,z,w in ((lx,A,B),(ly,B,A)):
        for i in arr: emit(x(z,i)); emit(-x(w,i))
    for i in early: emit(-x(A,i),-x(B,i))
    exact([x(A,i) for i in early],p)
    exact([x(B,i) for i in early],y)
    for i in E: emit(x(A,i))
    exact([x(B,i) for i in E],9 if inside else 8)

    debts=[]; high={}
    for i in J+E:
        red=[-x(i,j) for j in vs if i!=j]
        card(red,14,True)
        if not slack: card(red,14); continue
        with ITotalizer(lits=red,ubound=16,top_id=pool.top) as t:
            f.extend(t.cnf.clauses); pool.top=t.top_id
            emit(-t.rhs[16]); debts.extend(t.rhs[14:16]); high[i]=-t.rhs[14]
    card(debts,slack)
    common={(i,j):AND(("common",i,j),[x(B,i),x(B,j),x(i,j)])
            for i,j in combinations(E,2)}
    emit(*[AND(("hp",i,j),[t]+([high[i],high[j]] if slack else []))
           for (i,j),t in common.items()])
    S={i:OR(("source",i),[t for (a,b),t in common.items() if a==i]) for i in E}
    T={i:OR(("sink",i),[t for (a,b),t in common.items() if b==i]) for i in E}
    for i in E: emit(-S[i],-T[i])
    sees={}
    for side,flags,flank in ((0,S,A),(1,T,B)):
        pop=[]
        for i in J:
            sees[side,i]=OR(("sees",side,i),
                [AND(("contact",side,i,e),[flags[e],x(e,i)]) for e in E])
            pop.append(AND(("pop",side,i),[sees[side,i],x(flank,i)]))
        card(pop,8)
    for i in J:
        for j in J:
            if i==j: continue
            g=neg(circ(i,j))
            emit(g,-x(A,i),-x(B,j),-x(i,j))
            emit(g,-x(A,i),-sees[0,j],-x(i,j))
            emit(g,-x(B,j),-sees[1,i],-x(i,j))

    # Red degrees near each physical boundary: in the column-first
    # schedule the first five span at most free blue edges; likewise
    # the last five in the row-first schedule. Their owners are all
    # nonflanks, distinct from the unavoidable flank holes.
    az,bz=A,B
    avail={(A,False):ny-y+int(inside)*0, (A,True):y+int(inside),
           (B,False):nx-p+int(not inside), (B,True):p+int(inside)}
    # Outside exceptional E sees A but not B, before B or after B?
    # Physical order B,E,A puts that exceptional red neighbor AFTER B.
    if not inside:
        avail[B,False]-=1; avail[B,True]+=1
    assert avail[A,False]+avail[A,True]==15 and avail[B,False]+avail[B,True]==15
    for d in (0,1):
        need={k:0 for k in avail}
        l,r=0,39
        for h in range(8):
            row=(d+h)%2==0
            for z in (A,B):
                need[z,row]+=l<=z<r if row else l<z<=r
            if row: r-=1
            else: l+=1
        holes=sum(max(0,n-avail[k]) for k,n in need.items())
        free=3-holes
        if d==0: card([x(i,j) for i,j in combinations(vs[-5:],2)],free)
        else:
            top={}
            for ch,other in ((lx,ly),(ly,lx)):
                for k,i in enumerate(ch[:5]):
                    top[i]=before(i,other[4-k]) if 4-k<len(other) else True
            used=[AND(("first five blue",i,j),[u,w,x(i,j)])
                  for (i,u),(j,w) in combinations(top.items(),2)]
            card(used,free)

    for z,w,order in ((A,B,early+lx+[B]+E),
                      (B,A,ly[::-1]+early[::-1]+[A]+E[::-1])):
        rk={i:[v("level",z,i,r) for r in range(3)] for i in order}
        for i,ls in rk.items():
            emit(-x(z,i),*ls)
            for u in ls: emit(-u,x(z,i))
            for u,t in combinations(ls,2): emit(-u,-t)
            if i in E: emit(-x(B,i),-ls[0])
        emit(rk[w][0])
        for r in range(3): card([rk[i][r] for i in order],9)
        for i,j in combinations(order,2):
            for r in range(3):
                for s in range(r+1): emit(-rk[i][r],-rk[j][s],-x(i,j))

    # Exact red recurrence on a variable merge, compressed by chains.
    # state(a,b,h) is forced by a red alternating h-edge path starting
    # a,b and moving inwards. For each pivot b scan each physical chain
    # towards the candidate outer endpoint; cumulative states summarize
    # ALL eligible inner endpoints. No fourth-order enumeration needed.
    def state(a,b,h): return -x(a,b) if h==1 else v("alt",a,b,h)
    for b in vs:
        for left in (True,False):
            def earlier(i,j): return before(i,j) if left else before(j,i)
            for ch in chains:
                seq=[c for c in (ch[::-1] if left else ch)
                     if c!=b and earlier(c,b) is not False]
                if not seq: continue
                prev=[False]*8
                acc={}
                for c in seq:
                    g=earlier(c,b)
                    for h in range(1,9):
                        u=v("cumulative",b,left,c,h)
                        emit(neg(prev[h-1]),u)
                        emit(neg(g),-state(b,c,h),u)
                        prev[h-1]=u
                    acc[c]=prev.copy()
                for a in vs:
                    if a==b or earlier(a,b) is False: continue
                    # A farthest unconditionally eligible c subsumes
                    # every earlier cumulative term. Retain all later
                    # conditional terms, since a may move in the merge.
                    fixed=-1; opts=[]
                    for k,c in enumerate(seq):
                        t=False if a==c else earlier(a,c)
                        if t is True: fixed=k
                        elif t is not False: opts.append((k,t))
                    qs=([(fixed,True)] if fixed>=0 else [])+[(k,t) for k,t in opts if k>fixed]
                    for k,t in qs:
                        c=seq[k]
                        for h,u in enumerate(acc[c],1):
                            emit(neg(t),x(a,b),-u,*([state(a,b,h+1)] if h<8 else []))

    # Two forward two-edge paths plus the extreme edge, guarded by
    # physical comparisons, are exactly a blue sorted five-perimeter.
    for b in vs:
        lo=[i for i in vs if i!=b and before(i,b) is not False]
        hi=[i for i in vs if i!=b and before(b,i) is not False]
        for i in lo:
            for j in hi:
                if i==j or before(i,j) is False: continue
                g=[neg(before(i,b)),neg(before(b,j))]
                emit(*g,-x(i,b),-x(b,j),v("two",i,j))
                emit(*g,-v("two",i,b),-v("two",b,j),-x(i,j))

    def verify(model):
        yes={t for t in model if t>0}
        def holds(t): return t if type(t) is bool else (abs(t) in yes)==(t>0)
        order=sorted(vs,key=lambda j:sum(holds(before(i,j)) for i in vs if i!=j))
        assert all(holds(before(i,j)) for i,j in combinations(order,2))
        rows=[sum(1<<j for j in vs if i!=j and x(order[i],order[j]) in yes) for i in vs]
        def blue(i,j): return rows[i]>>j&1
        @lru_cache(None)
        def paths(i,j,h,r):
            if j-i<h or blue(i,j): return 0
            if h==1: return 1
            return sum(paths(i,k,h-1,0) if r else paths(k,j,h-1,1) for k in range(i+1,j))
        I,R=[sum(paths(i,j,9,r) for i,j in pairs) for r in (0,1)]
        C=sum(all(blue(q[h-1],q[h]) for h in range(5)) for q in combinations(vs,5))
        print("physical blue rows",rows,"independent (I,R,C)",(I,R,C),flush=True)
        assert not(I or R or C)
        raise SystemExit

    with Solver(name="g4",bootstrap_with=f) as s:
        for budget in (300,1100,4000,14000,45000):
            if monotonic()>stop: break
            s.conf_budget(budget)
            ans=s.solve_limited()
            if ans is True: verify(s.get_model())
            if ans is False: return "UNSAT"
    return "UNKNOWN"

for k,case in enumerate(cases):
    stop=monotonic()+(start+249-monotonic())/(len(cases)-k)
    print("inside,early X,early Y,slack",case,run(*case,stop),flush=True)
```
