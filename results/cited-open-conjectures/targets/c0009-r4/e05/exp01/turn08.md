```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# Extend the full-nine experiment to a full EIGHT-common arc. The ninth
# slot of its rank class is free; neither of the two rank classes is
# incorrectly treated as saturated. Test all 19 fixed-cut representatives.
N, s = 40, 8
V = tuple(range(N))
pairs = tuple(combinations(V, 2))
a, b = 0, s+1
W = tuple(range(1, b))
H = tuple(range(b+1, N))
K = (b,) + H + (a,)
clock = monotonic()

def bound(f,p,xs,k,lower=False,guard=None):
    xs=list(xs)
    if (lower and k<=0) or (not lower and k>=len(xs)): return
    if (lower and k>len(xs)) or (not lower and k<0):
        cc=[[]]
    elif lower and k==len(xs):
        cc=[[x] for x in xs]
    elif not lower and k==0:
        cc=[[-x] for x in xs]
    elif not lower and k==1 and len(xs)<=10:
        cc=[[-x,-y] for x,y in combinations(xs,2)]
    else:
        fn=CardEnc.atleast if lower else CardEnc.atmost
        cc=fn(xs,bound=k,vpool=p,encoding=EncType.seqcounter).clauses
    if guard is None: f.extend(cc)
    else: f.extend([-guard]+cl for cl in cc)

def base():
    p=IDPool()
    f=[]
    E=[[0]*N for _ in V]
    for i,j in pairs: E[i][j]=E[j][i]=p.id()
    yes=p.id();f.append([yes])
    fixed={E[a][b]:True}
    for w in W: fixed[E[w][a]]=fixed[E[w][b]]=True
    for i,j in combinations(W,2): fixed[E[i][j]]=False
    f.extend([x if val else -x] for x,val in fixed.items())
    C,O={},{}
    for z in H:
        A,B=E[a][z],E[b][z]
        h,o=p.id(),p.id(); C[z],O[z]=h,o
        f.extend(([-h,A],[-h,B],[h,-A,-B],[-o,-A],[-o,-B],[o,A,B]))
    cg={c:p.id() for c in range(12,16)}
    f.append(list(cg.values()))
    for c,g in cg.items():
        bound(f,p,C.values(),c-s,guard=g)
        bound(f,p,C.values(),c-s,True,g)
        bound(f,p,O.values(),c-10,guard=g)
    for i,j in combinations(H,2):
        f.append([-E[b][i],-E[a][j],-E[i][j]])

    for side,(anchor,partner) in enumerate(((a,b),(b,a))):
        wr,hr=(1,3) if side==0 else (3,1)
        rank={partner:{2:yes}}
        for w in W: rank[w]={wr:yes}
        for z in H:
            rr={r:p.id() for r in (1,2,3)}
            rank[z]=rr
            member=E[anchor][z]
            f.append([-member]+list(rr.values()))
            bound(f,p,rr.values(),1)
            f.extend([-x,member] for x in rr.values())
            f.append([-C[z],rr[hr]])
        bound(f,p,[E[anchor][z] for z in H],25-s-1,True)
        for r in (1,2,3):
            offset=s*int(r==wr)+int(r==2)
            col=[rank[z][r] for z in H]
            bound(f,p,col,7-offset,True)
            bound(f,p,col,9-offset)
            if r==wr: continue

            # In the bipartite blue graph W versus this red level L, a
            # matching leaves at most 9-|W| vertices of L uncovered.
            # L at rank hr contains every opposite-arc common neighbor:
            # the SAME matching restricts to >= c-9 actual common edges.
            targets=[(z,rank[z][r]) for z in H]
            if r==2: targets.append((partner,yes))
            columns=[[] for _ in W]
            unmatched=[]
            for z,rz in targets:
                row=[]
                for i,w in enumerate(W):
                    x=p.id()
                    f.extend(([-x,rz],[-x,E[z][w]]))
                    row.append(x);columns[i].append(x)
                skip=p.id();unmatched.append(skip)
                f.append([-rz,skip]+row)
                bound(f,p,row,1)
            for col in columns: bound(f,p,col,1)
            bound(f,p,unmatched,9-s)

        order=tuple(range(anchor+1,N))+tuple(range(anchor))
        incoming={z:[] for z in order}
        outgoing={z:[] for z in order}
        for j,z in enumerate(order):
            for r,rz in rank[z].items():
                sup=[]
                for x in order[:j]:
                    edge=E[x][z]
                    for k,rx in rank[x].items():
                        if k>=r: f.append([-rz,-rx,-edge])
                        if k==r-1:
                            if rx==yes: sup.append(edge)
                            else:
                                h=p.id();f.extend(([-h,rx],[-h,edge]));sup.append(h)
                if r>1: f.append([-rz]+sup)
            for x in order[:j]:
                if min(rank[x])>=max(rank[z]) or fixed.get(E[x][z]) is False:
                    continue
                m=p.id()
                f.extend(([-m,E[anchor][x]],[-m,E[anchor][z]],[-m,E[x][z]]))
                incoming[z].append(m);outgoing[x].append(m)

        # Stronger simultaneous matching within each anchor neighborhood.
        # Double its vertices into left/right copies; a forward blue edge
        # gives a left-to-right edge. A vertex cover of size k leaves
        # >= d-k original vertices with NEITHER copy covered, independent.
        # Thus a matching has size >= d-9. Its arcs form at most 9 paths
        # since the cyclic anchor order, cut immediately after it, is linear.
        starts=[]
        for z in order:
            y=p.id();starts.append(y)
            f.append([-E[anchor][z],y]+incoming[z])
            bound(f,p,incoming[z],1)
            bound(f,p,outgoing[z],1)
        bound(f,p,starts,9)

    # A monotone C5 meets the contiguous red W in at most one vertex.
    # K is the cyclic complement in order, even when the red cut splits W.
    prev={(i,j):E[x][y] for i,x in enumerate(K) for j,y in enumerate(K) if i<j}
    for d in (2,3,4):
        cur={}
        for i,j in combinations(range(len(K)),2):
            if j-i<d: continue
            h=-E[K[i]][K[j]] if d==4 else p.id()
            cur[i,j]=h
            for k in range(i+d-1,j): f.append([-prev[i,k],-E[K[k]][K[j]],h])
            if d==3:
                f.extend([-E[w][K[i]],-h,-E[w][K[j]]] for w in W)
        prev=cur
    for z in V: bound(f,p,[E[z][j] for j in V if j!=z],27)
    return p.top,E,f,fixed,cg

top,E,basef,fixed,cg=base()
alt=(0,9,1,8,2,7,3,6,4,5)
perms=(alt,tuple(9-i for i in alt))

def redf(shift):
    p=IDPool(start_from=top+1)
    f=[];lin=tuple((j-shift)%N for j in V)
    prev={}
    for t in range(2,11):
        cur={}
        for gap in range(t-1,N):
            for i in range(N-gap):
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
    # Exact path clauses that become short under fixed colors. The
    # seven-W copies with an anchor incur almost no generation overhead.
    for size in (8,7):
        extras=[z for z in combinations(K,10-size)
                if size==8 or a in z or b in z]
        for core in combinations(W,size):
            for ext in extras:
                order=sorted(core+ext,key=lambda i:(i+shift)%N)
                for perm in perms:
                    path=[order[i] for i in perm]
                    edges=[E[i][j] for i,j in zip(path,path[1:])]
                    if not any(fixed.get(x) is True for x in edges):
                        short.add(tuple(sorted(x for x in edges if x not in fixed)))
    return f+list(short)

def certificate(rows):
    def blue(i,j): return rows[i]>>j&1
    @lru_cache(None)
    def red(i,j,t,r):
        if j-i+1<t or blue(i,j): return 0
        if t==2: return 1
        if r: return sum(red(i,k,t-1,0) for k in range(i+1,j))
        return sum(red(k,j,t-1,1) for k in range(i+1,j))
    return tuple(sum(red(i,j,10,r) for i,j in pairs) for r in (0,1))+(
        sum(blue(i,j)&blue(j,k)&blue(k,l)&blue(l,m)&blue(i,m)
            for i,j,k,l,m in combinations(V,5)),)

def cut_search(side,u,cs,seconds):
    shift=u if side=='X' else u+39-s
    ruled=set()
    with Glucose4(bootstrap_with=basef) as solver:
        solver.append_formula(redf(shift))
        for c in cg:
            if c not in cs: solver.add_clause([-cg[c]])
        def test(asm,secs):
            secs=min(secs,max(0.05,clock+278-monotonic()))
            timer=Timer(secs,solver.interrupt);timer.daemon=True;timer.start()
            try: ans=solver.solve_limited(assumptions=asm,expect_interrupt=True)
            finally: timer.cancel();timer.join();solver.clear_interrupt()
            if ans is True:
                positive=set(solver.get_model());rows=[0]*N
                for i,j in pairs:
                    if E[i][j] in positive:
                        x,y=(i+shift)%N,(j+shift)%N
                        rows[x]|=1<<y;rows[y]|=1<<x
                counts=certificate(rows)
                print('FULL BLUE MASKS, bit j = neighbor j',list(map(hex,rows)),
                      '(I,R,C)',counts,'branch',side,u,flush=True)
                assert counts==(0,0,0)
            return ans
        ans=test([],seconds)
        if ans is not None: return (set(cs),False) if not ans else (set(),True)
        for c in sorted(cs,reverse=True):
            if monotonic()>clock+276: break
            ans=test([cg[c]],0.65*seconds)
            if ans is True: return ruled,True
            if ans is False:
                ruled.add(c);solver.add_clause([-cg[c]])
    return ruled,False

todo={(side,u):set(range(12,16)) for side,m in [('Y',s//2),('X',(38-s)//2)]
      for u in range(1,m+1)}
print('full-eight two-arc representatives',sum(map(len,todo.values())),
      'base clauses',len(basef),flush=True)
found=False
for budget in (1.4,4.0,12.0):
    for (side,u),cs in todo.items():
        if not cs or found or monotonic()>clock+275: continue
        no,found=cut_search(side,u,cs,budget)
        cs.difference_update(no)
        print('full',side,'8; u',u,'newly UNSAT c',sorted(no),'remaining',sorted(cs),
              'elapsed',round(monotonic()-clock,1),flush=True)
    if found or not any(todo.values()) or monotonic()>clock+275: break
print('remaining by cut',{key:sorted(cs) for key,cs in todo.items() if cs},
      'remaining by c',dict(Counter(c for cs in todo.values() for c in cs)),
      'elapsed',round(monotonic()-clock,1))
```
