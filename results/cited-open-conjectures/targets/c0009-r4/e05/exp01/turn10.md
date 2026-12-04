```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from threading import Timer
from time import monotonic
from math import comb
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# Delete ALL noncommon vertices from a nine-common arc, preserving the
# original cut. With h deletions, projected anchor degrees are >=25-h
# individually and sum to >=50-h: no deletion costs both anchors a neighbor.
# Test the remaining 39-vertex cut first, then all two-hole projections.
clock=monotonic()
alt=(0,9,1,8,2,7,3,6,4,5)
perms=(alt,tuple(9-i for i in alt))

def card(f,p,ls,k,lower=False,guard=None):
    ls=list(ls)
    if (lower and k<=0) or (not lower and k>=len(ls)): return
    if (lower and k>len(ls)) or (not lower and k<0): cc=[[]]
    elif lower and k==len(ls): cc=[[x] for x in ls]
    elif not lower and k==0: cc=[[-x] for x in ls]
    elif not lower and k==1 and len(ls)<=12:
        cc=[[-x,-y] for x,y in combinations(ls,2)]
    else:
        fn=CardEnc.atleast if lower else CardEnc.atmost
        cc=fn(ls,bound=k,vpool=p,encoding=EncType.seqcounter).clauses
    if guard is None: f.extend(cc)
    else: f.extend([-guard]+cl for cl in cc)

@lru_cache(None)
def base(h):
    n=40-h
    p=IDPool(); f=[]
    a,b=0,10
    W=tuple(range(1,10)); H=tuple(range(11,n)); K=(b,)+H+(a,)
    E=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2): E[i][j]=E[j][i]=p.id()
    yes=p.id();f.append([yes])
    fixed={E[a][b]:True}
    for w in W: fixed[E[a][w]]=fixed[E[b][w]]=True
    for i,j in combinations(W,2): fixed[E[i][j]]=False
    f.extend([x if val else -x] for x,val in fixed.items())
    C,O={},{}
    for z in H:
        A,B=E[a][z],E[b][z]
        x,o=p.id(),p.id(); C[z],O[z]=x,o
        f.extend(([-x,A],[-x,B],[x,-A,-B],[-o,-A],[-o,-B],[o,A,B]))
    cg={c:p.id() for c in range(12,16)}
    f.append(list(cg.values()))
    for c,g in cg.items():
        card(f,p,C.values(),c-9,True,g)
        card(f,p,C.values(),c-9,False,g)
        card(f,p,O.values(),c-10,False,g)
    for i,j in combinations(H,2):
        f.append([-E[b][i],-E[a][j],-E[i][j]])

    for side,(anchor,partner) in enumerate(((a,b),(b,a))):
        wr,hr=(1,3) if side==0 else (3,1)
        rank={partner:{2:yes}}
        rank.update({w:{wr:yes} for w in W})
        levels=(2,3) if side==0 else (1,2)
        for z in H:
            rr={r:p.id() for r in levels};rank[z]=rr
            member=E[anchor][z]
            f.append([-member]+list(rr.values()))
            card(f,p,rr.values(),1)
            f.extend([-x,member] for x in rr.values())
            f.append([-C[z],rr[hr]])
        card(f,p,[E[anchor][z] for z in H],15-h,True)
        for r in levels:
            offset=int(r==2)
            col=[rank[z][r] for z in H]
            card(f,p,col,9-offset)
            card(f,p,col,7-h-offset,True)
            targets=[(z,rank[z][r]) for z in H]
            if r==2: targets.append((partner,yes))
            columns=[[] for _ in W]
            for z,rz in targets:
                row=[]
                for i,w in enumerate(W):
                    x=p.id();row.append(x);columns[i].append(x)
                    f.extend(([-x,rz],[-x,E[z][w]]))
                f.append([-rz]+row);card(f,p,row,1)
            for col in columns: card(f,p,col,1)
        order=tuple(range(anchor+1,n))+tuple(range(anchor))
        for j,z in enumerate(order):
            for r,rz in rank[z].items():
                sup=[]
                for x in order[:j]:
                    e=E[x][z]
                    for k,rx in rank[x].items():
                        if k>=r: f.append([-rz,-rx,-e])
                        if k==r-1:
                            if rx==yes: sup.append(e)
                            else:
                                d=p.id();f.extend(([-d,rx],[-d,e]));sup.append(d)
                if r>1: f.append([-rz]+sup)

    # Every W vertex also has anchor order K. Track its three classes,
    # particularly the forced middle rank of an adjacent H-common vertex.
    # This additional rank coloring need not be canonical.
    for w in W:
        rank={b:{1:yes},a:{r:p.id() for r in (2,3)}}
        f.append(list(rank[a].values()));card(f,p,rank[a].values(),1)
        for z in H:
            R={r:p.id() for r in (1,2,3)};rank[z]=R
            f.append([-E[w][z]]+list(R.values()))
            card(f,p,R.values(),1)
            f.extend([-x,E[w][z]] for x in R.values())
            f.append([-E[w][z],-C[z],R[2]])
        for r in (1,2,3):
            col=[R[r] for R in rank.values() if r in R]
            card(f,p,col,9)
        for i,j in combinations(K,2):
            for r,x in rank[i].items():
                for t,y in rank[j].items():
                    if r>=t: f.append([-x,-y,-E[i][j]])

    prev={(i,j):E[x][y] for i,x in enumerate(K) for j,y in enumerate(K) if i<j}
    for d in (2,3,4):
        cur={}
        for i,j in combinations(range(len(K)),2):
            if j-i<d: continue
            end=-E[K[i]][K[j]] if d==4 else p.id()
            cur[i,j]=end
            for k in range(i+d-1,j): f.append([-prev[i,k],-E[K[k]][K[j]],end])
            if d==3: f.extend([-E[w][K[i]],-end,-E[w][K[j]]] for w in W)
        prev=cur
    for z in range(n): card(f,p,[E[z][j] for j in range(n) if j!=z],27)
    return p.top,E,f,fixed,cg

def cut_formula(h,shift):
    n=40-h;top,E,_,fixed,cg=base(h)
    p=IDPool(start_from=top+1);f=[]
    lin=tuple((j-shift)%n for j in range(n))
    ix={z:i for i,z in enumerate(lin)}
    prev={}
    for t in range(2,11):
        cur={}
        for gap in range(t-1,n):
            for i in range(n-gap):
                j=i+gap
                for r in (0,1):
                    cl=[E[lin[i]][lin[j]]]
                    if t>2: cl.append(-prev[(i,j-1,0) if r else (i+1,j,1)])
                    if t<10:
                        x=p.id();cur[i,j,r]=x;cl.append(x)
                        if gap>=t:
                            sub=(i+1,j,r) if r else (i,j-1,r)
                            f.append([-cur[sub],x])
                    f.append(cl)
        prev=cur
    short=set()
    W=tuple(range(1,10)); H=tuple(range(11,n)); K=(10,)+H+(0,)
    for k in (8,9):
        for core in combinations(W,k):
            for ext in combinations(K,10-k):
                q=sorted(core+ext,key=ix.__getitem__)
                for perm in perms:
                    path=[q[i] for i in perm]
                    edges=[E[i][j] for i,j in zip(path,path[1:])]
                    if not any(fixed.get(x) is True for x in edges):
                        short.add(tuple(sorted(x for x in edges if x not in fixed)))
    f.extend(short)

    # A prefix of b-neighbors and a suffix of a-neighbors in H have
    # every cross edge red. If the original cut splits one segment,
    # compare its two linear pieces separately. A red ordered K5,5
    # on separated sets gives both forbidden alternating paths.
    def pieces(seg):
        return [seg[:j] for j in range(1,len(seg)) if ix[seg[j-1]]>ix[seg[j]]] + [
            seg[next((j for j in range(1,len(seg)) if ix[seg[j-1]]>ix[seg[j]]),0):]]
    thresholds={}
    def ge5(anchor,seg):
        key=anchor,seg
        if key not in thresholds:
            y=p.id();thresholds[key]=y
            card(f,p,[E[anchor][z] for z in seg],4,guard=-y)
        return thresholds[key]
    for cut in range(5,len(H)-4):
        for L in pieces(H[:cut]):
            for R in pieces(H[cut:]):
                if min(len(L),len(R))>=5:
                    f.append([-ge5(10,L),-ge5(0,R)])
    return f

def certify(rows):
    n=len(rows)
    def blue(i,j): return rows[i]>>j&1
    @lru_cache(None)
    def red(i,j,t,r):
        if j-i+1<t or blue(i,j): return 0
        if t==2: return 1
        if r: return sum(red(i,k,t-1,0) for k in range(i+1,j))
        return sum(red(k,j,t-1,1) for k in range(i+1,j))
    return tuple(sum(red(i,j,10,r) for i,j in combinations(range(n),2)) for r in (0,1))+(
        sum(blue(i,j)&blue(j,k)&blue(k,l)&blue(l,m)&blue(i,m)
            for i,j,k,l,m in combinations(range(n),5)),)

def search(h,shift,cs,budget,deadline):
    n=40-h;_,E,basef,_,cg=base(h);done={}
    with Glucose4(bootstrap_with=basef) as s:
        s.append_formula(cut_formula(h,shift))
        for c in cg:
            if c not in cs: s.add_clause([-cg[c]])
        def test(asm,t):
            timer=Timer(max(.02,min(t,deadline-monotonic())),s.interrupt)
            timer.daemon=True;timer.start()
            try: ans=s.solve_limited(assumptions=asm,expect_interrupt=True)
            finally: timer.cancel();timer.join();s.clear_interrupt()
            if ans is True:
                positive=set(s.get_model())
                actual,=[c for c,g in cg.items() if g in positive]
                rows=[0]*n
                for i,j in combinations(range(n),2):
                    if E[i][j] in positive:
                        x,y=(i+shift)%n,(j+shift)%n
                        rows[x]|=1<<y;rows[y]|=1<<x
                counts=certify(rows);assert counts==(0,0,0),counts
                done[actual]='SAT';s.add_clause([-cg[actual]])
            return ans
        ans=test([],budget)
        if ans is False: return {c:'UNSAT' for c in cs}
        for c in sorted(cs,reverse=True):
            if c in done or monotonic()>deadline: continue
            ans=test([cg[c]],budget*.8)
            if ans is False: done[c]='UNSAT';s.add_clause([-cg[c]])
    return done

def projections(h):
    # Count both representative hole placements and coarse (side,u,c)
    # branches. A coarse branch falls only if EVERY allowed hole set does.
    n=40-h; arc=9+h
    mp={}
    for side,dist in [('X',arc+1),('Y',39-arc)]:
        for u in range(1,39-dist):
            v=u+dist
            for holes in combinations(range(1,arc+1),h):
                reflected=tuple(sorted(arc+1-i for i in holes))
                if (u,holes)>(39-v,reflected): continue
                shift=u if side=='X' else v
                small=shift-sum((shift+i)%40<shift for i in holes)
                refl=n-1-((small+10)%n)
                for c in range(12,16): mp[side,u,holes,c]=min(small,refl),c
    return mp

for h,stop in [(1,65),(2,274)]:
    mp=projections(h)
    shifts=sorted({shift for shift,c in mp.values()})
    result={}
    if h==1:
        for key in set(mp.values()):
            if key[0]!=30: result[key]='UNSAT'  # previous exact projection
    for budget in ((7,19) if h==1 else (1.7,4.2,12)):
        for shift in shifts:
            cs={c for sh,c in mp.values() if sh==shift and (sh,c) not in result}
            if not cs or monotonic()>clock+stop: continue
            ans=search(h,shift,cs,budget,clock+stop+1)
            result.update({(shift,c):z for c,z in ans.items()})
        print('holes',h,'budget',budget,'proj disposition',dict(Counter(result.values())),
              'of',len(set(mp.values())),'elapsed',round(monotonic()-clock,1),flush=True)
        if len(result)==len(set(mp.values())) or monotonic()>clock+stop: break
    groups=defaultdict(list)
    for (side,u,holes,c),key in mp.items(): groups[side,u,c].append(key)
    coarse=[key for key,vals in groups.items() if all(result.get(v)=='UNSAT' for v in vals)]
    print('holes',h,'exact excluded hole placements',
          sum(result.get(v)=='UNSAT' for v in mp.values()),'of',len(mp),
          'coarse anchor branches',len(coarse),'of',len(groups),
          'by side,c',dict(sorted(Counter((s,c) for s,u,c in coarse).items())),
          'UNSAT c by normalized shift',
          {sh:[c for c in range(12,16) if result.get((sh,c))=='UNSAT'] for sh in shifts},
          flush=True)
```
