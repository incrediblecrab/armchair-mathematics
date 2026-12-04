```python
from collections import defaultdict, Counter
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
masks = {0:168110929840439978, 1:186142920535966376,
         2:190650918209847936|190650918209847968,
         3:191777917628317696|191777917628320256|191777917628318208|191777917628318336,
         4:192059667482935296}
remaining = {0:list(range(29,40)),1:list(range(27,39)),2:list(range(26,38)),
             3:list(range(24,35)),4:list(range(27,32))}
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
assert [len(groups[c]) for c in range(5)]==[2116,1058,966,690,1104]

def build(c,z):
    # Physical-position labels, with separate small counters for each full
    # clique and the outsiders. Each projected transition is the union over
    # all admissible core words and placements, hence gives a relaxation.
    words=groups[c]; cz=27-c
    slots=[[4+s for s in (0,1) if masks[c]>>(2*p+s)&1] for p in range(29)]
    def moves(p,k):
        if p<28 and (p!=cz or p+k==z):
            yield p+1,k
        if k<12 and slots[p]:
            yield p,k+1
    layers=[{(0,0)}]
    for i in range(40):
        layers.append({v for u in layers[-1] for v in moves(*u)})
    layers[-1]&={(28,12)}
    for i in reversed(range(40)):
        layers[i]={u for u in layers[i] if any(v in layers[i+1] for v in moves(*u))}
    if not layers[0]: return [[]],{},None
    # Cache possible prefix count/next-label pairs by projected position.
    C0=[[set() for h in range(3)] for p in range(29)]
    C1=[[set() for h in range(3)] for p in range(28)]
    for w in words:
        seq=w[c:]+b'\3'+w[:c]; cnt=[0,0,0]
        for p,a in enumerate(seq):
            for h in range(3):
                C0[p][h].add(cnt[h]); C1[p][h].add((cnt[h],a))
            if a<3: cnt[a]+=1
        for h in range(3): C0[28][h].add(cnt[h])
    arcs=[[set() for _ in range(4)] for i in range(40)]
    for i in range(40):
        for p,k in layers[i]:
            for q,l in moves(p,k):
                if (q,l) not in layers[i+1]: continue
                if q==p+1:
                    for h in range(3): arcs[i][h].update(C1[p][h])
                    arcs[i][3].update((k,a) for _,a in C1[p][0])
                else:
                    for a in slots[p]:
                        for h in range(3): arcs[i][h].update((r,a) for r in C0[p][h])
                        arcs[i][3].add((k,a))

    F=[[1]]; nv=1
    def var():
        nonlocal nv
        nv+=1
        return nv
    def add(*xs):
        if 1 not in xs:
            F.append([x for x in xs if x!=-1])
    def flags(ks):
        ks=sorted(ks)
        if len(ks)==1: return {ks[0]:1}
        f={k:var() for k in ks}
        add(*f.values())
        for a,b in combinations(f.values(),2): add(-a,-b)
        return f
    @lru_cache(None)
    def both(a,b):
        if a==-1 or b==-1 or a==-b: return -1
        if a==1 or a==b: return b
        if b==1: return a
        t=var(); add(-t,a); add(-t,b); add(t,-a,-b)
        return t
    def bound(xs,k,enc=EncType.seqcounter):
        nonlocal nv
        k-=xs.count(1); xs=[x for x in xs if abs(x)!=1]
        if k<0: F.append([])
        elif k<len(xs):
            f=CardEnc.atmost(xs,k,top_id=nv,encoding=enc)
            nv=max(nv,f.nv); F.extend(f.clauses)
    lab=[flags({a for r,a in arc[0]}) for arc in arcs]
    cnt=[]; rank=[]
    for h in range(4):
        total=12 if h==3 else 9
        T=[flags({r for r,a in arcs[i][h]}) for i in range(40)]+[{total:1}]
        cnt.append(T); rank.append([])
        for i in range(40):
            nxt=T[i+1]
            for r,st in T[i].items():
                feasible=[]
                for a,t in lab[i].items():
                    nr=r+(a==h if h<3 else a>=4)
                    if (r,a) in arcs[i][h] and nr in nxt:
                        add(-st,-t,nxt[nr]); feasible.append(t)
                    else: add(-st,-t)
                add(-st,*feasible)
            for nr,v in nxt.items():
                preds=[st for r,st in T[i].items() if any(
                    r+(a==h if h<3 else a>=4)==nr and (r,a) in arcs[i][h]
                    for a in lab[i])]
                add(-v,*preds)
            if h<3:
                rank[h].append({r:both(t,lab[i][h]) for r,t in T[i].items()
                                if (r,h) in arcs[i][h] and r<9})

    def status(i,j,a,b):
        if a==3 or b==3: return 1 if (b if a==3 else a)<3 else -1
        if i<z<j: a,b=b,a
        if a<3 and b<3: return -int(a>=b)
        return -int((a<3 and b==5) or (a==4 and (b<3 or b==5)))
    E={}
    for i,j in combinations(range(40),2):
        ps=[(li,lj,status(i,j,a,b)) for a,li in lab[i].items() for b,lj in lab[j].items()]
        ss={s for _,_,s in ps}
        e=1 if ss=={1} else -1 if ss=={-1} else var()
        E[i,j]=e
        if abs(e)>1:
            for a,b,s in ps:
                if s: add(-a,-b,s*e)
    def edge(i,j): return E[min(i,j),max(i,j)]

    # Direct small clauses from both paths on K9+x. For each possible
    # count of clique vertices before x, only one or two edges are relevant.
    P=[0,9,1,8,2,7,3,6,4,5]
    for h in range(3):
        for i in range(40):
            get={}
            def to(k):
                if k not in get:
                    poss=[(rk[k],edge(i,j)) for j,rk in enumerate(rank[h]) if j!=i and k in rk]
                    if not poss: v=-1
                    elif len({e for t,e in poss})==1:
                        v=poss[0][1]
                    else:
                        v=var()
                        for t,e in poss: add(-t,-v,e); add(-t,v,-e)
                    get[k]=v
                return get[k]
            for r,t in cnt[h][i].items():
                for walk in (P,P[::-1] if False else [9-v for v in P]):
                    pos=walk.index(r)
                    ns=walk[max(0,pos-1):pos]+walk[pos+1:pos+2]
                    add(lab[i].get(h,-1),-t,*(to(k-(k>r)) for k in ns))

    # Red interval DP: maximum inward path in either orientation.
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

    # Every blue perimeter admits the decomposition into a closing edge
    # and two increasing two-edge paths; no circular order variables.
    two={}
    for i,j in combinations(range(40),2):
        paths={(E[i,k],E[k,j]) for k in range(i+1,j)}; paths={p for p in paths if -1 not in p}
        f=1 if (1,1) in paths else var() if paths else -1
        two[i,j]=f
        for a,b in paths: add(-a,-b,f)
    for i,k,j in combinations(range(40),3): add(-E[i,j],-two[i,k],-two[k,j])
    for i in range(40): bound([edge(i,j) for j in range(40) if j!=i],27)
    bound([-e for e in E.values()],284,EncType.cardnetwrk)
    return F,E,lab

def verify(m):
    def blue(i,j): return m[i]>>j&1
    @lru_cache(None)
    def red(i,j,t,d):
        if blue(i,j): return 0
        if t==2: return 1
        if d==0: return sum(red(k,j,t-1,1) for k in range(i+1,j))
        return sum(red(i,k,t-1,0) for k in range(i+1,j))
    I,R=(sum(red(i,j,10,d) for i,j in combinations(range(40),2)) for d in (0,1))
    C=sum(blue(a,b)*blue(b,c)*blue(c,d)*blue(d,e)*blue(e,a) for a,b,c,d,e in combinations(range(40),5))
    return I,R,C

done=defaultdict(list); stopped=[]; found=False
for c in [4,3,2,1,0]:
    for z in remaining[c]:
        if monotonic()-start>252: break
        t=monotonic(); F,E,lab=build(c,z)
        with Solver(name='cadical195',bootstrap_with=F) as s:
            ans=None
            deadline=min(start+257,t+(40 if c==4 else 22))
            while ans is None and monotonic()<deadline:
                s.conf_budget(18000)
                ans=s.solve_limited()
            stat=s.accum_stats()
            if ans:
                model=set(s.get_model()); m=[0]*40
                for (i,j),e in E.items():
                    if e in model: m[i]|=1<<j; m[j]|=1<<i
                ct=verify(m)
                print("BLUE masks",m,"independent (I,R,C)",ct,flush=True)
                assert ct==(0,0,0)
                found=True
            elif ans is False: done[c].append(z)
            else: stopped.append((c,z))
            print("physical projection",c,z,"status",ans,"clauses",len(F),"conflicts",stat['conflicts'],
                  "seconds",round(monotonic()-t,2),"elapsed",round(monotonic()-start,1),flush=True)
        if found: break
    if found or monotonic()-start>252: break
new=2*sum(len(groups[c]) for c,js in remaining.items() if set(done[c])==set(js))
print("new exhausted anchor cases",dict(done),"timeout anchor cases",stopped,
      "new fully exhausted word-cuts",new,"cumulative",13368+new,"remaining",11868-new)
```
