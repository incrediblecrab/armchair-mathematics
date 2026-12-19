```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# Generalize full-nine to an arc of TEN vertices with NINE common neighbors.
# The exceptional vertex may have either exclusive type or be outside. Delete
# it first: both projected anchor degrees are >=24, and at least one is >=25.
# An UNSAT 39-projection excludes every insertion mapped to it. A SAT
# projection does not exclude or certify anything at 40.
clock = monotonic()
alt = (0,9,1,8,2,7,3,6,4,5)
perms = (alt,tuple(9-i for i in alt))

def card(f,p,xs,k,lower=False,guard=None):
    xs=list(xs)
    if (lower and k<=0) or (not lower and k>=len(xs)): return
    if (lower and k>len(xs)) or (not lower and k<0): cc=[[]]
    elif lower and k==len(xs): cc=[[x] for x in xs]
    elif not lower and k==0: cc=[[-x] for x in xs]
    elif not lower and k==1 and len(xs)<=10:
        cc=[[-x,-y] for x,y in combinations(xs,2)]
    else:
        fn=CardEnc.atleast if lower else CardEnc.atmost
        cc=fn(xs,bound=k,vpool=p,encoding=EncType.seqcounter).clauses
    if guard is None: f.extend(cc)
    else: f.extend([-guard]+cl for cl in cc)

@lru_cache(maxsize=2)
def base(hole):
    n=40 if hole else 39
    V=tuple(range(n)); P=tuple(combinations(V,2))
    a=0; b=11 if hole else 10
    W=tuple(j for j in range(1,b) if j!=hole)
    H=tuple(range(b+1,n))
    K=(b,)+H+(a,)
    T=H+((hole,) if hole else ())
    p=IDPool();f=[]
    E=[[0]*n for _ in V]
    for i,j in P: E[i][j]=E[j][i]=p.id()
    yes=p.id();f.append([yes])
    fixed={E[a][b]:True}
    for w in W: fixed[E[w][a]]=fixed[E[w][b]]=True
    for i,j in combinations(W,2): fixed[E[i][j]]=False
    f.extend([x if v else -x] for x,v in fixed.items())
    if hole: f.append([-E[a][hole],-E[b][hole]])

    C={};O=[]
    for z in T:
        A,B=E[a][z],E[b][z]
        o=p.id();O.append(o)
        f.extend(([-o,-A],[-o,-B],[o,A,B]))
        if z!=hole:
            h=p.id();C[z]=h
            f.extend(([-h,A],[-h,B],[h,-A,-B]))
    cg={c:p.id() for c in range(12,16)}
    f.append(list(cg.values()))
    for c,g in cg.items():
        card(f,p,C.values(),c-9,guard=g)
        card(f,p,C.values(),c-9,True,g)
        card(f,p,O,c-10,guard=g)
    for i,j in combinations(H,2):
        f.append([-E[b][i],-E[a][j],-E[i][j]])

    loss=[]
    for side,(anchor,partner) in enumerate(((a,b),(b,a))):
        wr,hr=(1,3) if side==0 else (3,1)
        rank={partner:{2:yes}}
        rank.update({w:{wr:yes} for w in W})
        levels=(2,3) if side==0 else (1,2)
        for z in T:
            rr={r:p.id() for r in levels};rank[z]=rr
            member=E[anchor][z]
            f.append([-member]+list(rr.values()))
            card(f,p,rr.values(),1)
            f.extend([-x,member] for x in rr.values())
            if z in C: f.append([-C[z],rr[hr]])
        slack=[] if hole else [p.id()]
        loss+=slack
        card(f,p,[E[anchor][z] for z in T]+slack,15,True)
        for r in levels:
            offset=int(r==2)
            col=[rank[z][r] for z in T]
            card(f,p,col,9-offset)
            card(f,p,col+slack,7-offset,True)

            # A blue matching from each of the other levels into the red
            # K9 W must saturate that level. In particular it saturates
            # the entire opposite-arc common set when r=hr.
            targets=[(z,rank[z][r]) for z in T]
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
    card(f,p,loss,1)

    # Count the number of vertices of a cyclic C5 in the short arc.
    # Three require w_i,hole,w_j; four would include consecutive W's.
    U=tuple(range(1,b))
    prev={(i,j):E[x][y] for i,x in enumerate(K) for j,y in enumerate(K) if i<j}
    for d in (2,3,4):
        cur={}
        for i,j in combinations(range(len(K)),2):
            if j-i<d: continue
            end=-E[K[i]][K[j]] if d==4 else p.id()
            cur[i,j]=end
            for k in range(i+d-1,j): f.append([-prev[i,k],-E[K[k]][K[j]],end])
            if d==3:
                for z in U: f.append([-E[z][K[i]],-end,-E[z][K[j]]])
            if d==2 and hole:
                for w in W:
                    x,y=sorted((hole,w))
                    f.append([-E[x][y],-E[y][K[i]],-end,-E[K[j]][x]])
        prev=cur
    if hole:
        for x in W:
            for y in W:
                if x<hole<y:
                    for i,j in combinations(K,2):
                        f.append([-E[x][hole],-E[hole][y],-E[y][i],-E[i][j],-E[j][x]])
    for z in V: card(f,p,[E[z][j] for j in V if j!=z],27)
    return p.top,E,f,fixed,cg,W

def redpart(n,shift,top,E,fixed,W):
    p=IDPool(start_from=top+1);f=[]
    lin=tuple((j-shift)%n for j in range(n))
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
    outside=tuple(sorted(set(lin)-set(W)))
    for k in (8,9):
        for core in combinations(W,k):
            for ext in combinations(outside,10-k):
                q=sorted(core+ext,key=lambda i:(i+shift)%n)
                for perm in perms:
                    path=[q[i] for i in perm]
                    edges=[E[i][j] for i,j in zip(path,path[1:])]
                    if not any(fixed.get(x) is True for x in edges):
                        short.add(tuple(sorted(x for x in edges if x not in fixed)))
    return f+list(short)

def cert(rows):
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

def search(hole,shift,cs,seconds,deadline):
    n=40 if hole else 39
    top,E,basef,fixed,cg,W=base(hole)
    done={}
    with Glucose4(bootstrap_with=basef) as s:
        s.append_formula(redpart(n,shift,top,E,fixed,W))
        for c in cg:
            if c not in cs: s.add_clause([-cg[c]])
        def test(asm,secs):
            timer=Timer(max(.02,min(secs,deadline-monotonic())),s.interrupt)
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
                counts=cert(rows);assert counts==(0,0,0),counts
                if n==40:
                    print('FULL BLUE MASKS, bit j = neighbor j',list(map(hex,rows)),
                          '(I,R,C)',counts,'normalized a shift, hole, c',
                          shift,hole,actual,flush=True)
                done[actual]='SAT'
                s.add_clause([-cg[actual]])
            return ans
        ans=test([],seconds)
        if ans is False: return {c:'UNSAT' for c in cs}
        if ans is True and n==40: return done
        for c in sorted(cs,reverse=True):
            if c in done or monotonic()>deadline: continue
            ans=test([cg[c]],seconds*.72)
            if ans is False: done[c]='UNSAT';s.add_clause([-cg[c]])
            if ans is True and n==40: break
    return done

# Generate reflection representatives from actual original labels, including
# self-reflecting cuts where gap ranks h and 11-h are equivalent.
branches={}
for side,dist in [('X',11),('Y',29)]:
    for u in range(1,39-dist):
        v=u+dist
        for h in range(1,11):
            if (u,h)>(39-v,11-h): continue
            shift=u if side=='X' else v
            deleted=(shift+h)%40
            small=shift-int(deleted<shift)
            # In 39, reflection reverses W and swaps its two anchors.
            other=38-((small+10)%39)
            proj=min(small,other)
            for c in range(12,16): branches[side,u,h,c]=(proj,c)
assert len(branches)==720
projs=defaultdict(set)
for shift,c in branches.values(): projs[shift].add(c)
result={}
for budget in (1.3,3.8):
    for shift,cs in sorted(projs.items()):
        todo=cs-{c for c in cs if (shift,c) in result}
        if not todo or monotonic()>clock+166: continue
        ans=search(0,shift,todo,budget,clock+169)
        result.update({(shift,c):status for c,status in ans.items()})
    print('39 projection budget',budget,'complete results',dict(Counter(result.values())),
          'of',sum(map(len,projs.values())),'elapsed',round(monotonic()-clock,1),flush=True)

ruled={key for key,proj in branches.items() if result.get(proj)=='UNSAT'}
print('39 exclusions by normalized shift',
      {s:sorted(c for c in cs if result.get((s,c))=='UNSAT') for s,cs in sorted(projs.items())},
      'full 40 cases excluded via deletion',len(ruled),
      'by (side,c)',dict(sorted(Counter((s,c) for s,u,h,c in ruled).items())),flush=True)
direct=set()
groups=defaultdict(set)
for key in sorted(branches):
    if key not in ruled:
        side,u,h,c=key
        groups[side,u,h].add(c)
# Spread the remaining time over placements, favoring holes near arc
# endpoints: there the nine-clique red clauses often propagate strongly.
order=sorted(groups,key=lambda g:(min(g[2],11-g[2]),g[1],g[0],g[2]))
found=False
for side,u,h in order:
    if monotonic()>clock+271: break
    shift=u if side=='X' else u+29
    ans=search(h,shift,groups[side,u,h],1.3,clock+276)
    for c,status in ans.items():
        if status=='UNSAT': direct.add((side,u,h,c))
        if status=='SAT': found=True
    if found: break
print('additional direct full exclusions',len(direct),
      'by (side,c)',dict(sorted(Counter((s,c) for s,u,h,c in direct).items())),
      'first 24',sorted(direct)[:24],'total excluded',len(ruled|direct),'of',len(branches),
      'elapsed',round(monotonic()-clock,1))
```
