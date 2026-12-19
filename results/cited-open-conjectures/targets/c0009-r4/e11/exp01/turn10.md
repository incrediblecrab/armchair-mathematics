```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
c = 3
mask = 191777917628317696 | 191777917628320256 | 191777917628318208 | 191777917628318336
cz = 27-c
mid = 13-c
# These six anchor cases are the only open ones for cut 3. In each,
# turn 7 exhausted every split except zero outsiders before core[mid].
targets = {(z-cz, 12-(z-cz)) for z in range(29,35)}

def ok(w,c):
    v=w[c:]+w[:c]; n=len(v); split=n-c; col=[1]*n
    for i in reversed(range(n-1)):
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
    for k in range(19):
        if not ok(w,k): continue
        u=0
        for a in w[:k]+b'\3'+w[k:]:
            if a not in tr[u]: tr[u][a]=len(tr); tr.append({})
            u=tr[u][a]
words=[]
def join(s,a,b,d):
    if len(s)==28:
        if s[c]!=3: return
        w=s[:c]+s[c+1:]
        if ok(w,c): words.append(w[c:]+b'\3'+w[:c])
        return
    if len(s)==c:
        if 3 in tr[a] and 3 in tr[b] and 3 in tr[d]:
            join(s+b'\3',tr[a][3],tr[b][3],tr[d][3])
        return
    if 0 in tr[a] and 0 in tr[b]: join(s+b'\0',tr[a][0],tr[b][0],d)
    if 1 in tr[a] and 0 in tr[d]: join(s+b'\1',tr[a][1],b,tr[d][0])
    if 1 in tr[b] and 1 in tr[d]: join(s+b'\2',a,tr[b][1],tr[d][1])
join(b'',0,0,0)
assert len(words)==690
slots=[[4+s for s in (0,1) if p>mid and mask>>(2*p+s)&1] for p in range(29)]
print("cut 3 slots after split:",[(p,ss) for p,ss in enumerate(slots) if ss],flush=True)

P=(0,9,1,8,2,7,3,6,4,5)
walks=P,tuple(9-i for i in P)
@lru_cache(None)
def templates(r,s):
    # Abstract vertices 0..8 = clique ranks; 9=x, 10=y with x<y.
    seq=list(range(9))
    if s>=0: seq.insert(s,10)
    seq.insert(r,9)
    out=set()
    for sub in combinations(seq,10):
        for walk in walks:
            edges=frozenset(tuple(sorted((sub[a],sub[b]))) for a,b in zip(walk,walk[1:])
                            if max(sub[a],sub[b])>=9)
            out.add(edges)
    return [t for t in out if not any(u<t for u in out)]

def build(early,late):
    z=cz+early; n=28+early+late; total=early+late
    def moves(p,k):
        if p<28 and (p!=cz or k==early): yield p+1,k
        if k<total and slots[p]: yield p,k+1
    layers=[{(0,0)}]
    for i in range(n): layers.append({v for u in layers[-1] for v in moves(*u)})
    layers[-1]&={(28,total)}
    for i in reversed(range(n)):
        layers[i]={u for u in layers[i] if any(v in layers[i+1] for v in moves(*u))}
    if not layers[0]: return [[]],{},n
    c0=[[set() for h in range(3)] for p in range(29)]
    c1=[[set() for h in range(3)] for p in range(28)]
    for w in words:
        cnt=[0]*3
        for p,a in enumerate(w):
            for h in range(3):
                c0[p][h].add(cnt[h]); c1[p][h].add((cnt[h],a))
            if a<3: cnt[a]+=1
        for h in range(3): c0[28][h].add(cnt[h])
    arcs=[[set() for h in range(4)] for i in range(n)]
    for i in range(n):
        for p,k in layers[i]:
            for q,l in moves(p,k):
                if (q,l) not in layers[i+1]: continue
                if q==p+1:
                    for h in range(3): arcs[i][h].update(c1[p][h])
                    arcs[i][3].update((k,a) for _,a in c1[p][0])
                else:
                    for a in slots[p]:
                        for h in range(3): arcs[i][h].update((r,a) for r in c0[p][h])
                        arcs[i][3].add((k,a))

    F=[[1]]; nv=1
    def var():
        nonlocal nv
        nv+=1; return nv
    def add(*xs):
        if 1 not in xs: F.append([x for x in xs if x!=-1])
    def flags(ks):
        ks=sorted(ks)
        if len(ks)==1: return {ks[0]:1}
        f={k:var() for k in ks}; add(*f.values())
        for a,b in combinations(f.values(),2): add(-a,-b)
        return f
    @lru_cache(None)
    def both(a,b):
        if -1 in (a,b) or a==-b: return -1
        if a==1 or a==b: return b
        if b==1: return a
        t=var(); add(-t,a); add(-t,b); add(t,-a,-b)
        return t
    lab=[flags({a for r,a in arc[0]}) for arc in arcs]
    cnt=[]; rank=[]
    for h in range(4):
        T=[flags({r for r,a in arc[h]}) for arc in arcs]+[{9 if h<3 else total:1}]
        cnt.append(T); rank.append([])
        for i in range(n):
            for r,st in T[i].items():
                feasible=[]
                for a,t in lab[i].items():
                    nr=r+(a==h if h<3 else a>=4)
                    if (r,a) in arcs[i][h] and nr in T[i+1]:
                        add(-st,-t,T[i+1][nr]); feasible.append(t)
                    else: add(-st,-t)
                add(-st,*feasible)
            if h<3:
                rank[h].append({r:both(t,lab[i][h]) for r,t in T[i].items()
                                if (r,h) in arcs[i][h] and r<9})
    def status(i,j,a,b):
        if a==3 or b==3: return 1 if (b if a==3 else a)<3 else -1
        if i<z<j: a,b=b,a
        if a<3 and b<3: return -int(a>=b)
        return -int((a<3 and b==5) or (a==4 and (b<3 or b==5)))
    E={}
    for i,j in combinations(range(n),2):
        ps=[(li,lj,status(i,j,a,b)) for a,li in lab[i].items() for b,lj in lab[j].items()]
        ss={s for _,_,s in ps}
        e=1 if ss=={1} else -1 if ss=={-1} else var(); E[i,j]=e
        if abs(e)>1:
            for a,b,s in ps:
                if s: add(-a,-b,s*e)
    def edge(i,j): return E[min(i,j),max(i,j)]

    for h in range(3):
        X={}; R={}
        for i in range(n):
            for k in range(9):
                poss=[(rk[k],edge(i,j)) for j,rk in enumerate(rank[h]) if j!=i and k in rk]
                if not poss: v=-1
                elif len({e for t,e in poss})==1: v=poss[0][1]
                else:
                    v=var()
                    for t,e in poss: add(-t,-v,e); add(-t,v,-e)
                X[i,k]=v
            R[i]={r:both(v,-lab[i].get(h,-1)) for r,v in cnt[h][i].items()
                  if lab[i].get(h,-1)!=1}
            for r,u in R[i].items():
                for pat in templates(r,-1): add(-u,*(X[i,k] for k,b in pat))
        for i,j in combinations(range(n),2):
            for r,u in R[i].items():
                for s,v in R[j].items():
                    if r>s: continue
                    for pat in templates(r,s):
                        if not any(b==10 for a,b in pat) or not any(a==9 or b==9 for a,b in pat):
                            continue  # single-outside-vertex templates already included
                        add(-u,-v,*(E[i,j] if a==9 else X[i if b==9 else j,a] for a,b in pat))

    def extend(carry,red,prev,ban):
        if ban:
            add(-red,-prev)
            return -1
        if carry==1 or red==prev==1: return 1
        if -1 in (red,prev) or red==-prev: return carry
        if carry==-1 and red==1: return prev
        if carry==-1 and prev==1: return red
        v=var(); add(-carry,v); add(-red,-prev,v)
        return v
    L={}; H={}
    for width in range(1,n):
        for i in range(n-width):
            j=i+width
            for t in range(2,min(10,width+1)+1):
                L[t,i,j]=extend(L.get((t,i,j-1),-1),-E[i,j],
                                1 if t==2 else H[t-1,i+1,j],t==10)
                H[t,i,j]=extend(H.get((t,i+1,j),-1),-E[i,j],
                                1 if t==2 else L[t-1,i,j-1],t==10)
    two={}
    for i in range(n):
        for d in range(1,n):
            j=(i+d)%n
            ab={(edge(i,k),edge(k,j)) for l in range(1,d) for k in [(i+l)%n]}
            ab={t for t in ab if -1 not in t}
            f=1 if (1,1) in ab else var() if ab else -1
            two[i,j]=f
            for a,b in ab: add(-a,-b,f)
    for i,k,j in combinations(range(n),3):
        for a,b,d in ((i,k,j),(k,j,i),(j,i,k)):
            add(-edge(d,a),-two[a,b],-two[b,d])
    return F,E,n

def verify(m):
    n=len(m)
    def blue(i,j): return m[i]>>j&1
    @lru_cache(None)
    def red(i,j,t,d):
        if blue(i,j): return 0
        if t==2: return 1
        if d==0: return sum(red(k,j,t-1,1) for k in range(i+1,j))
        return sum(red(i,k,t-1,0) for k in range(i+1,j))
    I,R=(sum(red(i,j,10,d) for i,j in combinations(range(n),2)) for d in (0,1))
    C=sum(blue(a,b)*blue(b,c)*blue(c,d)*blue(d,e)*blue(e,a) for a,b,c,d,e in combinations(range(n),5))
    return I,R,C

# Deleting outsiders preserves the order, the anchor, and its entire
# neighborhood word. UNSAT for (e,l) therefore excludes every coordinatewise
# larger target. SAT for a smaller instance never excludes anything.
known=set(); timed=[]; found=False
for e,l in [(5,2),(5,4),(7,2),(6,4),(7,3),(8,2),
            (5,6),(6,5),(7,4),(8,3),(9,2)]+sorted(targets):
    covered={q for q in targets-known if q[0]>=e and q[1]>=l}
    if not covered or monotonic()-start>252: continue
    t0=monotonic(); F,E,n=build(e,l)
    with Solver(name='cadical195',bootstrap_with=F) as s:
        ans=None
        end=min(start+259,t0+(12 if n<40 else 38))
        while ans is None and monotonic()<end:
            s.conf_budget(5500); ans=s.solve_limited()
        if ans:
            model=set(s.get_model()); m=[0]*n
            for (i,j),v in E.items():
                if v in model: m[i]|=1<<j; m[j]|=1<<i
            ct=verify(m); assert ct==(0,0,0),ct
            if n==40: print("BLUE masks",m,"independent (I,R,C)",ct,flush=True); found=True
        elif ans is False: known.update(covered)
        else: timed.append((e,l))
        print("pre/post",e,l,"n",n,"status",ans,"conflicts",s.accum_stats()['conflicts'],
              "new target anchors excluded",sorted(cz+a for a,b in covered) if ans is False else [],
              "seconds",round(monotonic()-t0,2),flush=True)
    if found: break
new=1380 if known==targets else 0
print("cut 3 remaining anchors",sorted(cz+a for a,b in targets-known),"budget stops",timed,
      "new fully exhausted word-cuts",new,"cumulative",15576+new,"remaining",9660-new)
```
