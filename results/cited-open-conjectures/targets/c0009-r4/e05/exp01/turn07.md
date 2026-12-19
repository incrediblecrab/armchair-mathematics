```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# Two occupied arcs. One arc consists of precisely nine common neighbors.
# Normalize ONLY the cyclic constraints as a,W,b,H; a shift specifies the
# original linear cut for every red clause and for the final certificate.
clock = monotonic()
N = 40
V = tuple(range(N))
P = tuple(combinations(V, 2))
a, b = 0, 10
W = tuple(range(1, 10))
H = tuple(range(11, 40))
K = (b,) + H + (a,)
alt = (0, 9, 1, 8, 2, 7, 3, 6, 4, 5)
perms = (alt, tuple(9-i for i in alt))

def card(f,p,xs,k,lower=False,guard=None):
    xs = list(xs)
    if (lower and k <= 0) or (not lower and k >= len(xs)):
        return
    if (lower and k > len(xs)) or (not lower and k < 0):
        clauses = [[]]
    elif lower and k == len(xs):
        clauses = [[x] for x in xs]
    elif not lower and k == 0:
        clauses = [[-x] for x in xs]
    elif not lower and k == 1 and len(xs) <= 10:
        clauses = [[-x,-y] for x,y in combinations(xs,2)]
    else:
        fn = CardEnc.atleast if lower else CardEnc.atmost
        clauses = fn(xs,bound=k,vpool=p,encoding=EncType.seqcounter).clauses
    if guard is None:
        f.extend(clauses)
    else:
        f.extend([-guard]+cl for cl in clauses)

def common_base():
    p = IDPool()
    f = []
    E = [[0]*N for _ in V]
    for i,j in P:
        E[i][j] = E[j][i] = p.id()
    yes = p.id()
    f.append([yes])
    fixed = {E[a][b]:True}
    for z in W:
        fixed[E[a][z]] = fixed[E[b][z]] = True
    for i,j in combinations(W,2):
        fixed[E[i][j]] = False
    f.extend([x if val else -x] for x,val in fixed.items())

    C, O = {}, {}
    for z in H:
        A,B = E[a][z],E[b][z]
        h,o = p.id(),p.id()
        C[z],O[z] = h,o
        f.extend(([-h,A],[-h,B],[h,-A,-B],[-o,-A],[-o,-B],[o,A,B]))
    ks = {k:p.id() for k in range(3,7)}
    f.append(list(ks.values()))
    for k,g in ks.items():
        card(f,p,C.values(),k,guard=g)
        card(f,p,C.values(),k,True,g)
        card(f,p,O.values(),k-1,guard=g)
    for i,j in combinations(H,2):
        # a,w,b,i,j,a would be a cyclically increasing blue C5.
        f.append([-E[b][i],-E[a][j],-E[i][j]])

    for side,(anchor,partner) in enumerate(((a,b),(b,a))):
        # W exhausts level 1 at a and level 3 at b. In H, common
        # vertices necessarily have ranks 3 at a and 1 at b.
        levels = (2,3) if side == 0 else (1,2)
        rank = {partner:{2:yes}}
        for z in W:
            rank[z] = {1 if side == 0 else 3:yes}
        for z in H:
            rank[z] = {r:p.id() for r in levels}
            rr = list(rank[z].values())
            f.extend(([-E[anchor][z]]+rr,[-rr[0],-rr[1]]))
            f.extend([-x,E[anchor][z]] for x in rr)
            f.append([-C[z],rank[z][3 if side==0 else 1]])
        card(f,p,[E[anchor][z] for z in H],15,True)
        for r in levels:
            col = [rank[z][r] for z in H]
            card(f,p,col,7-int(r==2),True)
            card(f,p,col,9-int(r==2))

            # Every one of these two level classes L is a red clique.
            # Alpha <= 9 gives a blue matching saturating L into W.
            # In particular the a-level-3 matching saturates ALL the
            # k=c-9 common vertices of H, not just some unspecified k.
            targets = [(z,rank[z][r]) for z in H]
            if r==2:
                targets.append((partner,yes))
            incoming = [[] for _ in W]
            for z,rz in targets:
                row = []
                for i,w in enumerate(W):
                    m = p.id()
                    f.extend(([-m,rz],[-m,E[w][z]]))
                    row.append(m)
                    incoming[i].append(m)
                f.append([-rz]+row)
                card(f,p,row,1)
            for ms in incoming:
                card(f,p,ms,1)

        order = tuple(range(anchor+1,N))+tuple(range(anchor))
        for j,z in enumerate(order):
            for r,rz in rank[z].items():
                sup = []
                for x in order[:j]:
                    e = E[x][z]
                    for s,rx in rank[x].items():
                        if s>=r:
                            f.append([-rz,-rx,-e])
                        if s==r-1:
                            if rx==yes:
                                sup.append(e)
                            else:
                                h = p.id()
                                f.extend(([-h,rx],[-h,e]))
                                sup.append(h)
                if r>1:
                    f.append([-rz]+sup)

    # In a blue cyclically increasing cycle at most one vertex lies in
    # the contiguous red clique W. A cycle using w is exactly w plus
    # a three-edge forward path in K with both endpoints blue to w.
    prev = {(i,j):E[x][y] for i,x in enumerate(K)
            for j,y in enumerate(K) if i<j}
    for d in (2,3,4):
        cur = {}
        for i,j in combinations(range(len(K)),2):
            if j-i<d:
                continue
            end = -E[K[i]][K[j]] if d==4 else p.id()
            cur[i,j] = end
            for k in range(i+d-1,j):
                f.append([-prev[i,k],-E[K[k]][K[j]],end])
            if d==3:
                for w in W:
                    f.append([-E[w][K[i]],-end,-E[w][K[j]]])
        prev = cur
    for z in V:
        card(f,p,[E[z][j] for j in V if j!=z],27)
    return p.top,E,f,fixed,ks

top,E,base,fixed,ks = common_base()

def red_clauses(shift):
    p = IDPool(start_from=top+1)
    f = []
    linear = tuple((j-shift)%N for j in V)
    prev = {}
    for t in range(2,11):
        cur = {}
        for gap in range(t-1,N):
            for i in range(N-gap):
                j=i+gap
                for r in (0,1):
                    cl=[E[linear[i]][linear[j]]]
                    if t>2:
                        cl.append(-prev[(i,j-1,0) if r else (i+1,j,1)])
                    if t<10:
                        x=p.id()
                        cur[i,j,r]=x
                        cl.append(x)
                        if gap>=t:
                            sub=(i+1,j,r) if r else (i,j-1,r)
                            f.append([-cur[sub],x])
                    f.append(cl)
        prev=cur

    # Short, definition-level red clauses with 8 or 9 vertices in W.
    short=set()
    for size in (8,9):
        for Q in combinations(W,size):
            for ext in combinations(K,10-size):
                order=sorted(Q+ext,key=lambda i:(i+shift)%N)
                for perm in perms:
                    path=[order[i] for i in perm]
                    edges=[E[x][y] for x,y in zip(path,path[1:])]
                    if not any(fixed.get(e) is True for e in edges):
                        short.add(tuple(sorted(e for e in edges if e not in fixed)))
    f.extend(short)
    return f

def certificate(rows):
    def blue(i,j):
        return rows[i]>>j&1
    @lru_cache(None)
    def red(i,j,t,r):
        if j-i+1<t or blue(i,j):
            return 0
        if t==2:
            return 1
        if r:
            return sum(red(i,k,t-1,0) for k in range(i+1,j))
        return sum(red(k,j,t-1,1) for k in range(i+1,j))
    return tuple(sum(red(i,j,10,r) for i,j in P) for r in (0,1))+(
        sum(blue(i,j)&blue(j,k)&blue(k,l)&blue(l,m)&blue(i,m)
            for i,j,k,l,m in combinations(V,5)),)

oldX={12:{1,2,3,4,5},13:{1,2,3,4,5,8},
      14:{1,2,3,4,5,8},15:{1,2,3,4,5}}
oldY={12:{4},13:{3,4},14:{4},15:{4}}
todo={}
for side,old,n in [('Y',oldY,4),('X',oldX,14)]:
    for u in range(1,n+1):
        cs={c for c in range(12,16) if u not in old[c]}
        if cs:
            todo[side,u]=cs

def test(side,u,cs,seconds):
    shift=u if side=='X' else u+30
    f=red_clauses(shift)
    ruled=set()
    with Glucose4(bootstrap_with=base) as s:
        s.append_formula(f)
        for k,g in ks.items():
            if k+9 not in cs:
                s.add_clause([-g])
        def solve(assumptions,limit):
            timer=Timer(limit,s.interrupt)
            timer.daemon=True
            timer.start()
            try:
                ans=s.solve_limited(assumptions=assumptions,expect_interrupt=True)
            finally:
                timer.cancel();timer.join();s.clear_interrupt()
            if ans is True:
                positive=set(s.get_model())
                rows=[0]*N
                for i,j in P:
                    if E[i][j] in positive:
                        x,y=(i+shift)%N,(j+shift)%N
                        rows[x]|=1<<y;rows[y]|=1<<x
                counts=certificate(rows)
                print('FULL BLUE MASKS, bit j = neighbor j',list(map(hex,rows)),
                      '(I,R,C)',counts,'branch',side,u,flush=True)
                assert counts==(0,0,0)
            return ans
        ans=solve([],seconds)
        if ans is False:
            return set(cs),False
        if ans is True:
            return ruled,True
        for c in sorted(cs,reverse=True):
            if monotonic()-clock>277:
                break
            ans=solve([ks[c-9]],0.7*seconds)
            if ans is True:
                return ruled,True
            if ans is False:
                ruled.add(c)
                s.add_clause([-ks[c-9]])
    return ruled,False

print('initially unresolved two-arc full-nine cases',
      sum(map(len,todo.values())),'of 72 reflection representatives',flush=True)
found=False
for budget in (1.7,4.0,12.0):
    for (side,u),cs in todo.items():
        if not cs or found or monotonic()-clock>264:
            continue
        no,found=test(side,u,cs,budget)
        cs.difference_update(no)
        print('full',side,'9; u',u,'newly UNSAT c',sorted(no),'remaining',sorted(cs),
              'elapsed',round(monotonic()-clock,1),flush=True)
    if found or not any(todo.values()) or monotonic()-clock>264:
        break
print('remaining by cut',{key:sorted(cs) for key,cs in todo.items() if cs},
      'remaining by c',dict(Counter(c for cs in todo.values() for c in cs)),
      'elapsed',round(monotonic()-clock,1))
```
