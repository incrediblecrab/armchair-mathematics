```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=monotonic()
c=2
cz=27-c
mid=13-c
mask=190650918209847936|190650918209847968
open_splits={26:[0,1],27:[0,1],28:[0,1],29:[0,1,2],30:[0,1,2],31:[0,1],
             32:[0],33:[0],34:[0],35:[0],36:[0],37:[0]}
slots=[[4+s for s in (0,1) if mask>>(2*p+s)&1] for p in range(29)]

def coreok(w,c):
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
        if not coreok(w,k): continue
        u=0
        for a in w[:k]+b'\3'+w[k:]:
            if a not in tr[u]: tr[u][a]=len(tr); tr.append({})
            u=tr[u][a]
words=[]
def join(s,a,b,d):
    if len(s)==28:
        w=s[:c]+s[c+1:]
        if coreok(w,c): words.append(w[c:]+b'\3'+w[:c])
        return
    A,B,D=tr[a],tr[b],tr[d]
    if len(s)==c:
        if 3 in A and 3 in B and 3 in D: join(s+b'\3',A[3],B[3],D[3])
        return
    if 0 in A and 0 in B: join(s+b'\0',A[0],B[0],d)
    if 1 in A and 0 in D: join(s+b'\1',A[1],b,D[0])
    if 1 in B and 1 in D: join(s+b'\2',a,B[1],D[1])
join(b'',0,0,0)
assert len(words)==966
pairs=list(combinations(range(3),2))
def projection(w,h,d):
    return bytes(x for x in w if x in (h,d,3))
projs={hd:sorted({projection(w,*hd) for w in words}) for hd in pairs}
assert [len(projs[hd]) for hd in pairs]==[21,1,46]
assert len(words)==len({tuple(projection(w,*hd) for hd in pairs) for w in words})
print("cut",c,"slots",[(p,s) for p,s in enumerate(slots) if s],
      "projected languages",[len(projs[hd]) for hd in pairs],flush=True)

# For each marked two-level word, close its 19-vertex graph under actual
# red P10 and blue perimeter threats. The resulting color implications
# are guarded by the selected projected word, not by an absolute gap.
def pairclose(w,h,d):
    n=len(w); z=w.index(3)
    ar=[i for i in range(n) if w[i]==h]; br=[i for i in range(n) if w[i]==d]
    M=[[0]*n for _ in range(n)]
    def put(i,j,v):
        assert M[i][j] in (0,v)
        M[i][j]=M[j][i]=v
    for i,j in combinations(range(n),2):
        a,b=w[i],w[j]
        if 3 in (a,b): put(i,j,1)
        elif (a<=b if i<z<j else a>=b): put(i,j,-1)
    per=[((a,b),(b,c),(c,d),(d,e),(a,e)) for a,b,c,d,e in combinations(range(n),5)]
    def red10():
        col=[1]*n
        for i in reversed(range(n-1)):
            row=1
            for j in range(i+1,n):
                if M[i][j]!=-1: continue
                a,b=1+col[j],1+row
                if max(a,b)>=10: return True
                row,col[j]=max(row,a),max(col[j],b)
        return False
    while True:
        if red10(): return None
        changed=False
        for i in ar:
            for j in br:
                if M[i][j]: continue
                M[i][j]=M[j][i]=-1
                blue=red10()
                M[i][j]=M[j][i]=int(blue)
                changed |= blue
        for t in per:
            vals=[M[i][j] for i,j in t]
            if -1 in vals: continue
            k=vals.count(0)
            if not k: return None
            if k==1:
                put(*t[vals.index(0)],-1); changed=True
        if not changed: break
    return tuple(tuple(M[i][j] for j in br) for i in ar)
closed={(h,d,w):pairclose(w,h,d) for h,d in pairs for w in projs[h,d]}
print("projected closures inconsistent",sum(v is None for v in closed.values()),
      "mandatory blue cross-edge range",
      [(hd,min(t),max(t)) for hd in pairs for t in
       [[sum(x==1 for row in m for x in row) for w in projs[hd]
         for m in [closed[*hd,w]] if m is not None]]],flush=True)

P=(0,9,1,8,2,7,3,6,4,5)
walks=P,tuple(9-i for i in P)
@lru_cache(None)
def templates(r,s):
    seq=list(range(9))
    if s>=0: seq.insert(s,10)
    seq.insert(r,9); out=set()
    for sub in combinations(seq,10):
        for walk in walks:
            edges=frozenset(tuple(sorted((sub[a],sub[b]))) for a,b in zip(walk,walk[1:])
                            if max(sub[a],sub[b])>=9)
            out.add(edges)
    return [t for t in out if not any(u<t for u in out)]
c0=[[set() for _ in range(3)] for p in range(29)]
c1=[[set() for _ in range(3)] for p in range(28)]
for w in words:
    cnt=[0]*3
    for p,a in enumerate(w):
        for h in range(3):
            c0[p][h].add(cnt[h]); c1[p][h].add((cnt[h],a))
        if a<3: cnt[a]+=1
    for h in range(3): c0[28][h].add(cnt[h])

def build(z,ks):
    n=40
    def moves(p,k):
        if p<28 and (p!=cz or p+k==z) and (p!=mid or k in ks): yield p+1,k
        if k<12 and slots[p]: yield p,k+1
    layers=[{(0,0)}]
    for i in range(n): layers.append({v for u in layers[-1] for v in moves(*u)})
    layers[-1]&={(28,12)}
    for i in reversed(range(n)):
        layers[i]={u for u in layers[i] if any(v in layers[i+1] for v in moves(*u))}
    if not layers[0]: return [[]],{}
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
    def oc(a):
        if not a: return -1
        if 1 in a or any(-v in a for v in a): return 1
        if len(a)==1: return next(iter(a))
        v=var(); add(-v,*a)
        for t in a: add(-t,v)
        return v
    def Or(xs): return oc(frozenset(xs)-{-1})
    def And(a,b): return -Or((-a,-b))
    lab=[flags({a for r,a in arc[0]}) for arc in arcs]
    cnt=[]; rank=[]
    for h in range(4):
        T=[flags({r for r,a in arc[h]}) for arc in arcs]+[{9 if h<3 else 12:1}]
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
                rank[h].append({r:And(t,lab[i][h]) for r,t in T[i].items()
                                if (r,h) in arcs[i][h] and r<9})

    def status(i,j,a,b):
        if a==3 or b==3: return 1 if (b if a==3 else a)<3 else -1
        if i<z<j: a,b=b,a
        if a<3 and b<3: return -int(a>=b)
        return -int((a<3 and b==5) or (a==4 and (b<3 or b==5)))
    E={}
    for i,j in combinations(range(n),2):
        ps=[(li,lj,status(i,j,a,b)) for a,li in lab[i].items() for b,lj in lab[j].items()]
        ss={s for _,_,s in ps}; e=1 if ss=={1} else -1 if ss=={-1} else var(); E[i,j]=e
        if abs(e)>1:
            for a,b,s in ps:
                if s: add(-a,-b,s*e)
    def edge(i,j): return E[min(i,j),max(i,j)]
    X={}
    for h in range(3):
        R={}
        for i in range(n):
            for k in range(9):
                poss=[(rk[k],edge(i,j)) for j,rk in enumerate(rank[h]) if j!=i and k in rk]
                if not poss: v=-1
                elif len({e for t,e in poss})==1: v=poss[0][1]
                else:
                    v=var()
                    for t,e in poss: add(-t,-v,e); add(-t,v,-e)
                X[i,h,k]=v
            R[i]={r:And(v,-lab[i].get(h,-1)) for r,v in cnt[h][i].items()
                  if lab[i].get(h,-1)!=1}
            for r,u in R[i].items():
                for pat in templates(r,-1): add(-u,*(X[i,h,k] for k,b in pat))
        for i,j in combinations(range(n),2):
            for r,u in R[i].items():
                for s,v in R[j].items():
                    if r>s: continue
                    for pat in templates(r,s):
                        if not any(b==10 for a,b in pat) or not any(a==9 or b==9 for a,b in pat):
                            continue
                        add(-u,-v,*(E[i,j] if a==9 else X[i if b==9 else j,h,a] for a,b in pat))

    for h,d in pairs:
        choices=flags(projs[h,d])
        for w,t in choices.items():
            if closed[h,d,w] is None: add(-t)
        for a,b in ((h,d),(d,h)):
            for r in range(9):
                def nprior(w):
                    pos=[p for p,x in enumerate(w) if x==a][r]
                    return w[:pos].count(b)
                positions={s:Or(t for w,t in choices.items() if nprior(w)==s) for s in range(10)}
                fixed={}
                for s in range(9):
                    colors={w:(closed[h,d,w][r][s] if a==h else closed[h,d,w][s][r])
                            for w in choices if closed[h,d,w] is not None}
                    for v in (-1,1):
                        fixed[s,v]=(1 if all(x==v for x in colors.values()) else
                                    Or(choices[w] for w,x in colors.items() if x==v))
                for i in range(n):
                    if r not in rank[a][i]: continue
                    st=rank[a][i][r]
                    for s,t in cnt[b][i].items(): add(-st,-t,positions[s])
                    for s in range(9):
                        for v in (-1,1):
                            add(-st,-fixed[s,v],v*X[i,b,s])

    # Split the path at a central edge. In/out states share no vertices:
    # the inward continuation lies in its open interior and the outward
    # continuation in its exterior. Use every split 3+7,...,7+3.
    def extend(carry,red,prev):
        if carry==1 or red==prev==1: return 1
        if -1 in (red,prev) or red==-prev: return carry
        if carry==-1 and red==1: return prev
        if carry==-1 and prev==1: return red
        v=var(); add(-carry,v); add(-red,-prev,v)
        return v
    L={}; H={}; A={}; B={}
    for width in range(1,n):
        for i in range(n-width):
            j=i+width; red=-E[i,j]
            for t in range(2,min(7,width+1)+1):
                L[t,i,j]=extend(L.get((t,i,j-1),-1),red,1 if t==2 else H.get((t-1,i+1,j),-1))
                H[t,i,j]=extend(H.get((t,i+1,j),-1),red,1 if t==2 else L.get((t-1,i,j-1),-1))
    for i in range(n-1):
        for j in reversed(range(i+1,n)):
            red=-E[i,j]
            for t in range(2,8):
                A[t,i,j]=extend(A.get((t,i,j+1),-1),red,1 if t==2 else B.get((t-1,i-1,j),-1))
                B[t,i,j]=extend(B.get((t,i-1,j),-1),red,1 if t==2 else A.get((t-1,i,j+1),-1))
            for t in range(3,8):
                add(-red,-A.get((t,i,j+1),-1),-H.get((10-t,i+1,j),-1))
                add(-red,-B.get((t,i-1,j),-1),-L.get((10-t,i,j-1),-1))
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
    return F,E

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

done=[]; limited=[]; attempted=[]
for z in [37,36,35,34,33,32,26,27,28,29,30,31]:
    if monotonic()-start>253: break
    attempted.append(z); t=monotonic(); F,E=build(z,open_splits[z])
    with Solver(name='cadical195',bootstrap_with=F) as s:
        ans=None; end=min(start+259,t+24)
        while ans is None and monotonic()<end:
            s.conf_budget(6000); ans=s.solve_limited()
        if ans:
            model=set(s.get_model()); m=[0]*40
            for (i,j),v in E.items():
                if v in model: m[i]|=1<<j; m[j]|=1<<i
            ct=verify(m)
            print("BLUE masks",m,"independent (I,R,C)",ct,flush=True)
            assert ct==(0,0,0)
        elif ans is False: done.append(z)
        else: limited.append(z)
        print("cut 2 anchor",z,"splits",open_splits[z],"status",ans,"conflicts",s.accum_stats()['conflicts'],
              "clauses",len(F),"seconds",round(monotonic()-t,1),"elapsed",round(monotonic()-start,1),flush=True)
        if ans: break
new=1932 if set(done)==set(open_splits) else 0
print("exhausted anchors",done,"timed out",limited,"unattempted",sorted(set(open_splits)-set(attempted)),
      "cumulative exhausted word-cuts",16956+new,"remaining",8280-new)
```
