```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from collections import defaultdict, Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
masks={
 0:[168110929840439978],1:[186142920535966376],
 2:[190650918209847936,190650918209847968],
 3:[191777917628317696,191777917628320256,191777917628318208,191777917628318336],
 4:[192059667482935296],5:[191567154993168384],
 10:[46889567256576,710078889984],11:[11722391814144],12:[2930597953536]}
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

def status(a,b):
    if a==3 or b==3: return 1 if (b if a==3 else a)%8<3 else -1
    if a>=8>b: a,b=b,a
    a,b=a%8,b%8
    if a<3 and b<3: return -int(a>=b)
    return -int((a<3 and b==5) or (a==4 and (b<3 or b==5)))
def coarse(t):
    x=t%32
    return (x//9 if x<27 else x-24)+8*(t>=32)

def build(c):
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
    def cap(xs,k,enc):
        nonlocal nv
        k-=xs.count(1); xs=[x for x in xs if abs(x)>1]
        if k<0: F.append([])
        elif k<len(xs):
            f=CardEnc.atmost(xs,k,top_id=nv,encoding=enc)
            F.extend(f.clauses); nv=max(nv,f.nv)
    z=27-c; words=[]
    for w in groups[c]:
        rr=[0,0,0]; t=[]
        for p,h in enumerate(w[c:]+b'\3'+w[:c]):
            if h==3: t.append(27)
            else:
                t.append(32*(p<z)+9*h+rr[h]); rr[h]+=1
        words.append(bytes(t))
    Q=[flags({w[p] for w in words}) for p in range(28)]

    # Reduced decision diagram for the EXACT projected word language.
    frontier={w:1 for w in words}
    for p in reversed(range(28)):
        pref=defaultdict(list)
        for w,v in frontier.items(): pref[w[:-1]].append((w[-1],v))
        cache={}; frontier={}
        for s,arcs in pref.items():
            key=tuple(sorted(arcs))
            if key not in cache:
                cache[key]=Or(And(Q[p][a],v) for a,v in key)
            frontier[s]=cache[key]
    add(frontier[b''])

    union=0
    for m in masks[c]: union|=m
    slots=[[28+s+32*(p<=z) for s in (0,1) if union>>(2*p+s)&1] for p in range(29)]
    occupied=[p for p,ss in enumerate(slots) if ss]
    # T[p,t]: >=t outsiders precede core vertex p. Distinguishes gap
    # zero from gap 28 and allows every split of a cut outsider run.
    T={-1:[1]+[-1]*13}; choices=[defaultdict(list) for _ in range(40)]
    anchor={}
    for p in range(29):
        prev=T[p-1]
        if p>=max(occupied): cur=[1]*13+[-1]
        elif not slots[p]: cur=prev
        else: cur=[1]+[var() for _ in range(12)]+[-1]
        T[p]=cur
        for k in range(1,13):
            add(-prev[k],cur[k]); add(-cur[k],cur[k-1])
        if p<28:
            for k in range(13):
                ev=And(cur[k],-cur[k+1])
                if p==z: anchor[p+k]=ev
                if ev==-1: continue
                for a,v in Q[p].items():
                    choices[p+k][a].append(And(ev,v))
        if slots[p]:
            for k in range(12):
                ev=And(cur[k+1],-prev[k+1])
                if ev==-1: continue
                ss=slots[p]; d=var() if len(ss)==2 else 1
                choices[p+k][ss[0]].append(And(ev,d))
                if len(ss)==2: choices[p+k][ss[1]].append(And(ev,-d))
    labs=[]; ranked=[]; levels=[]
    for d in choices:
        phys={a:Or(v) for a,v in d.items()}
        for a,b in combinations(phys.values(),2): add(-a,-b)
        add(*phys.values())
        labs.append({h:Or(v for a,v in phys.items() if coarse(a)==h) for h in {coarse(a) for a in phys}})
        ranked.append([Or(v for a,v in phys.items() if a%32==k) for k in range(27)])
        levels.append([Or(ranked[-1][9*h:9*h+9]) for h in range(3)])
    E={}
    for i,j in combinations(range(40),2):
        ps=[(li,lj,status(a,b)) for a,li in labs[i].items() for b,lj in labs[j].items()]
        ss={s for _,_,s in ps}; e=1 if ss=={1} else -1 if ss=={-1} else var()
        E[i,j]=e
        if abs(e)>1:
            for li,lj,s in ps:
                if s: add(-li,-lj,s*e)
    def edge(i,j): return E[min(i,j),max(i,j)]

    # For each red nine-clique K and x outside, use BOTH path clauses
    # on exactly K+x; only the edges incident with x need be mentioned.
    order=[0,9,1,8,2,7,3,6,4,5]
    incid=[]
    for r in range(10):
        N=[]
        for walk in (order,[9-v for v in order]):
            ns=[v if v<r else v-1 for i,v in enumerate(walk) if abs(i-walk.index(r))==1]
            N.append(tuple(ns))
        incid.append(N)
    passed=[-1]*27
    for i in range(40):
        X=[]
        for k in range(27):
            targets=[(ranked[j][k],edge(i,j)) for j in range(40) if j!=i and ranked[j][k]!=-1]
            v=var() if targets else -1; X.append(v)
            for t,e in targets:
                add(-t,-v,e); add(-t,v,-e)
        for h in range(3):
            for r in range(10):
                guard=[levels[i][h]]
                if r: guard.append(-passed[9*h+r-1])
                if r<9: guard.append(passed[9*h+r])
                for ns in incid[r]:
                    add(*guard,*(X[9*h+k] for k in ns))
        passed=[Or((p,t)) for p,t in zip(passed,ranked[i])]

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

    # Encode two-step blue paths on *both* arcs. For every missing
    # perimeter edge the four other edges now give forward propagation.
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
    for i in range(40):
        cap([edge(i,j) for j in range(40) if j!=i],27,EncType.seqcounter)
    cap([-e for e in E.values()],284,EncType.cardnetwrk)
    return F,E,anchor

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

def timed(s,assumptions,seconds):
    tm=Timer(seconds,s.interrupt); tm.daemon=True; tm.start()
    try: return s.solve_limited(assumptions=assumptions,expect_interrupt=True)
    finally: tm.cancel(); tm.join(); s.clear_interrupt()
def witness(s,E):
    model=set(s.get_model()); m=[0]*40
    for (i,j),e in E.items():
        if e in model: m[i]|=1<<j; m[j]|=1<<i
    ct=verify(m); print("BLUE masks",m,"independent (I,R,C)",ct,flush=True)
    assert ct==(0,0,0)

old=7326; newly=0; residual=[]; found=False
for c in [0,5,1,4,2,3,11,12,10]:
    if monotonic()-start>247: break
    F,E,anchor=build(c); st=monotonic()
    with Solver(name='g4',bootstrap_with=F) as s:
        ans=timed(s,[],min(10,260-(monotonic()-start)))
        unknown=[]
        if ans is None:
            # Distinct exact anchor-position subbranches. Block only
            # after an UNSAT answer, never after a timeout.
            for j,e in sorted(anchor.items(),key=lambda x:abs(x[0]-(33-c))):
                if e==-1: continue
                if monotonic()-st>27 or monotonic()-start>258:
                    unknown.append(j); continue
                v=timed(s,[e],1.6)
                if v is False: s.add_clause([-e])
                elif v is None: unknown.append(j)
                else: ans=True; break
            if not unknown and ans is not True: ans=False
        if ans: witness(s,E); found=True
        if ans is False: newly+=2*(len(groups[c])-(60 if c==10 else 0))
        else: residual.append((c,unknown))
        print("cut",c,"words",len(groups[c]),"clauses",len(F),"status",ans,
              "unresolved anchor positions",unknown,"conflicts",s.accum_stats()['conflicts'],
              "seconds",round(monotonic()-st,2),flush=True)
    if found: break
print("cumulative exhausted word-cuts",old+newly,"remaining",25236-old-newly,
      "newly exhausted",newly,"partial/timeout cuts",residual,"elapsed",round(monotonic()-start,1))
```
