```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from collections import defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
masks={0:168110929840439978,1:186142920535966376,
       2:190650918209847936|190650918209847968,
       3:191777917628317696|191777917628320256|191777917628318208|191777917628318336,
       4:192059667482935296}
remaining={0:[27,29,30,31,32,33,34,35,36,37,38,39],
           1:list(range(26,39)),2:list(range(25,38)),3:list(range(24,37)),
           4:list(range(27,33))}
# Turn 6 explicitly discharged j=28 for c=0 and j=33 for c=3.
remaining[3].remove(35) if False else None
remaining[3]=[30,29,31,28,32,27,33,26,34,25,24,36]

def coreok(w,c):
    v=w[c:]+w[:c]; n=len(v); split=n-c; col=[1]*n
    for i in range(n-2,-1,-1):
        row=1
        for j in range(i+1,n):
            if (v[i]<=v[j] if i<split<=j else v[i]>=v[j]):
                a,b=1+col[j],1+row
                if max(a,b)>=10: return False
                row,col[j]=max(row,a),max(col[j],b)
    return True
tr=[{}]
for ones in combinations(range(18),9):
    if any(t<2*i+1 for i,t in enumerate(ones)): continue
    w=bytes(int(j in ones) for j in range(18))
    for c in range(19):
        if not coreok(w,c): continue
        node=0
        for a in w[:c]+b'\3'+w[c:]:
            if a not in tr[node]: tr[node][a]=len(tr); tr.append({})
            node=tr[node][a]
groups=defaultdict(list)
def join(s,a,b,d):
    if len(s)==28:
        c=s.index(3)
        if c in masks:
            w=s[:c]+s[c+1:]
            if coreok(w,c): groups[c].append(w)
        return
    A,B,D=tr[a],tr[b],tr[d]
    if 0 in A and 0 in B: join(s+b'\0',A[0],B[0],d)
    if 1 in A and 0 in D: join(s+b'\1',A[1],b,D[0])
    if 1 in B and 1 in D: join(s+b'\2',a,B[1],D[1])
    if 3 in A and 3 in B and 3 in D: join(s+b'\3',A[3],B[3],D[3])
join(b'',0,0,0)

def build(c,jz):
    F=[[1]]; nv=1
    def var():
        nonlocal nv
        nv+=1
        return nv
    def add(*xs):
        if 1 not in xs: F.append([x for x in xs if x!=-1])
    def Or(xs):
        a=set(xs); a.discard(-1)
        if 1 in a or any(-x in a for x in a): return 1
        if not a: return -1
        if len(a)==1: return a.pop()
        v=var(); add(-v,*a)
        for x in a: add(-x,v)
        return v
    def And(a,b):
        if a==-1 or b==-1 or a==-b: return -1
        if a==1 or a==b: return b
        if b==1: return a
        t=var(); add(-t,a); add(-t,b); add(-a,-b,t)
        return t
    def flags(ks):
        ks=sorted(ks)
        if len(ks)==1: return {ks[0]:1}
        f={k:var() for k in ks}; add(*f.values())
        for a,b in combinations(f.values(),2): add(-a,-b)
        return f
    def cap(xs,k,enc=EncType.seqcounter):
        nonlocal nv
        k-=xs.count(1); xs=[x for x in xs if abs(x)>1]
        if k<0: F.append([])
        elif k<len(xs):
            f=CardEnc.atmost(xs,k,top_id=nv,encoding=enc)
            F.extend(f.clauses); nv=max(nv,f.nv)
    z=27-c; before=jz-z; words=[]
    for w in groups[c]:
        rr=[0,0,0]; t=[]
        for h in w[c:]+b'\3'+w[:c]:
            if h==3: t.append(27)
            else: t.append(9*h+rr[h]); rr[h]+=1
        words.append(bytes(t))
    Q=[flags({w[p] for w in words}) for p in range(28)]
    frontier={w:1 for w in words}
    for p in reversed(range(28)):
        pref=defaultdict(list)
        for w,v in frontier.items(): pref[w[:-1]].append((w[-1],v))
        cache={}; frontier={}
        for s,arcs in pref.items():
            key=tuple(sorted(arcs))
            if key not in cache: cache[key]=Or(And(Q[p][a],v) for a,v in key)
            frontier[s]=cache[key]
    add(frontier[b''])
    slots=[[28+s for s in (0,1) if masks[c]>>(2*p+s)&1] for p in range(29)]
    def moves(p,k):
        if p<28 and (p!=z or k==before):
            yield p+1,k
        if k<12 and slots[p]:
            yield p,k+1
    layers=[{(0,0)}]
    for i in range(40):
        layers.append({v for u in layers[-1] for v in moves(*u)})
    layers[-1]&={(28,12)}
    for i in reversed(range(40)):
        layers[i]={u for u in layers[i] if any(v in layers[i+1] for v in moves(*u))}
    if not layers[0]: return [[]],{},{}
    state=[flags(q) for q in layers]; lab=[]; rank=[]; levels=[]
    # Number of outsiders before a central core vertex is a useful exact
    # secondary split: every gap choice is still represented.
    mid=next(p for p in range(28) if (c+p)%28==13)
    splits={}
    for i in range(40):
        choices=defaultdict(list)
        for p,k in layers[i]:
            arcs=[v for v in moves(p,k) if v in layers[i+1]]
            st=state[i][p,k]; add(-st,*(state[i+1][v] for v in arcs))
            for q,l in arcs:
                ev=And(st,state[i+1][q,l])
                if q>p:
                    if p==mid: splits[k]=ev
                    for a,t in Q[p].items(): choices[a].append(And(ev,t))
                else:
                    ss=slots[p]; d=var() if len(ss)==2 else 1
                    choices[ss[0]].append(And(ev,d))
                    if len(ss)==2: choices[ss[1]].append(And(ev,-d))
        phys={a:Or(v) for a,v in choices.items()}
        for a,b in combinations(phys.values(),2): add(-a,-b)
        add(*phys.values())
        coarse=lambda a:a//9 if a<27 else a-24
        lab.append({h:Or(v for a,v in phys.items() if coarse(a)==h) for h in {coarse(a) for a in phys}})
        rank.append([phys.get(k,-1) for k in range(27)])
        levels.append([lab[-1].get(h,-1) for h in range(3)])
    assert lab[jz]=={3:1} or set(lab[jz])=={3}
    def status(i,j,a,b):
        if a==3 or b==3: return 1 if (b if a==3 else a)<3 else -1
        if i<jz<j: a,b=b,a
        if a<3 and b<3: return -int(a>=b)
        return -int((a<3 and b==5) or (a==4 and (b<3 or b==5)))
    E={}
    for i,j in combinations(range(40),2):
        ps=[(li,lj,status(i,j,a,b)) for a,li in lab[i].items() for b,lj in lab[j].items()]
        ss={s for _,_,s in ps}; e=1 if ss=={1} else -1 if ss=={-1} else var()
        E[i,j]=e
        if abs(e)>1:
            for li,lj,s in ps:
                if s: add(-li,-lj,s*e)
    def edge(i,j): return E[min(i,j),max(i,j)]
    order=[0,9,1,8,2,7,3,6,4,5]
    incid=[]
    for r in range(10):
        N=[]
        for walk in (order,[9-v for v in order]):
            N.append(tuple(v if v<r else v-1 for i,v in enumerate(walk) if abs(i-walk.index(r))==1))
        incid.append(N)
    passed=[-1]*27
    for i in range(40):
        X=[]
        for k in range(27):
            targets=[(rank[j][k],edge(i,j)) for j in range(40) if j!=i and rank[j][k]!=-1]
            v=var() if targets else -1; X.append(v)
            for t,e in targets: add(-t,-v,e); add(-t,v,-e)
        for h in range(3):
            for r in range(10):
                guard=[levels[i][h]]
                if r: guard.append(-passed[9*h+r-1])
                if r<9: guard.append(passed[9*h+r])
                for ns in incid[r]: add(*guard,*(X[9*h+k] for k in ns))
        passed=[Or((p,t)) for p,t in zip(passed,rank[i])]
    L,H={},{}
    for width in range(1,40):
        for i in range(40-width):
            j=i+width; e=E[i,j]
            for t in range(2,min(10,width+1)+1):
                l,h=(var(),var()) if t<10 else (-1,-1)
                L[t,i,j],H[t,i,j]=l,h
                if t<10 and width>=t:
                    add(-L[t,i,j-1],l); add(-H[t,i+1,j],h)
                add(e,-(1 if t==2 else H[t-1,i+1,j]),l)
                add(e,-(1 if t==2 else L[t-1,i,j-1]),h)
    two={}
    for i in range(40):
        for d in range(1,40):
            j=(i+d)%40
            ab=[(edge(i,k),edge(k,j)) for t in range(1,d) for k in [(i+t)%40]]
            ab=[(a,b) for a,b in ab if -1 not in (a,b)]
            v=1 if (1,1) in ab else var() if ab else -1; two[i,j]=v
            for a,b in ab: add(-a,-b,v)
    for i,k,j in combinations(range(40),3):
        for a,b,d in ((i,k,j),(k,j,i),(j,i,k)):
            add(-edge(d,a),-two[a,b],-two[b,d])
    # The mixed relation is symmetric: there is a common blue neighbor
    # on each open arc. ALL mixed vertices relative to i form a red clique,
    # including nonneighbors of i. The two other cliques are subsets of N(i).
    mixed={(i,j):And(two[i,j],two[j,i]) for i,j in combinations(range(40),2)}
    for i in range(40):
        others=[j for j in range(40) if j!=i]
        cap([mixed[min(i,j),max(i,j)] for j in others],9)
        cap([And(edge(i,j),-two[i,j]) for j in others],9)
        cap([And(edge(i,j),-two[j,i]) for j in others],9)
        cap([edge(i,j) for j in others],27)
    cap([-e for e in E.values()],284,EncType.cardnetwrk)
    return F,E,splits

def verify(m):
    def blue(i,j): return m[i]>>j&1
    @lru_cache(None)
    def alt(i,j,t,d):
        if blue(i,j): return 0
        if t==2: return 1
        if d==0: return sum(alt(k,j,t-1,1) for k in range(i+1,j))
        return sum(alt(i,k,t-1,0) for k in range(i+1,j))
    I,R=(sum(alt(i,j,10,d) for i,j in combinations(range(40),2)) for d in (0,1))
    C=sum(blue(a,b)*blue(b,c)*blue(c,d)*blue(d,e)*blue(e,a) for a,b,c,d,e in combinations(range(40),5))
    return I,R,C
def timed(s,ass,sec):
    tm=Timer(sec,s.interrupt); tm.daemon=True; tm.start()
    try: return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally: tm.cancel(); tm.join(); s.clear_interrupt()

dead=13368; found=False; timedout=[]; completed=[]
for c in [4,3,2,1,0]:
    js=sorted(remaining[c],key=lambda j:-abs(j-(33-c)))
    for j in js:
        if monotonic()-start>252: break
        F,E,splits=build(c,j)
        with Solver(name='g4',bootstrap_with=F) as s:
            ans=timed(s,[],3)
            left=[]
            if ans is None:
                for k,ev in sorted(splits.items()):
                    if monotonic()-start>257: left.append(k); continue
                    v=timed(s,[ev],0.85)
                    if v is False: s.add_clause([-ev])
                    elif v is None: left.append(k)
                    else: ans=True; break
                if not left and ans is not True: ans=False
            if ans:
                model=set(s.get_model()); m=[0]*40
                for (i,h),e in E.items():
                    if e in model: m[i]|=1<<h; m[h]|=1<<i
                ct=verify(m); print("BLUE masks",m,"independent (I,R,C)",ct,flush=True)
                assert ct==(0,0,0)
                found=True
            print("cut",c,"anchor",j,"status",ans,"remaining middle splits",left,
                  "conflicts",s.accum_stats()['conflicts'],"elapsed",round(monotonic()-start,1),flush=True)
            if ans is False: completed.append((c,j))
            if ans is None: timedout.append((c,j,left))
        if found: break
    if all((c,j) in completed for j in js):
        dead+=2*len(groups[c])
    if found or monotonic()-start>252: break
print("cumulative exhausted word-cuts",dead,"remaining",25236-dead,
      "newly exhausted (cut,anchor)",completed,"timeouts",timedout)
```
