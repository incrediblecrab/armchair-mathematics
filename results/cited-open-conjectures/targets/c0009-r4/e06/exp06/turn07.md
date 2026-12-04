```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from math import comb
from threading import Timer
from time import monotonic
from pysat.solvers import Minisat22

start = monotonic()

def tile(sizes, rows):
    part = [(i,j) for i,s in enumerate(sizes) for j in range(s)]
    B = [[False]*len(part) for _ in part]
    for u,v in combinations(range(len(part)),2):
        i,x = part[u]
        j,y = part[v]
        if i == j:
            z = False
        elif j == i+1:
            z = bool(rows[i][x] >> y & 1)
        elif (i,j) == (0,len(sizes)-1):
            t = 1 << x
            for M in rows:
                t0 = 0
                for h,r in enumerate(M):
                    if t >> h & 1:
                        t0 |= r
                t = t0
            z = not (t >> y & 1)
        else:
            z = True
        B[u][v] = B[v][u] = z
    return B

@lru_cache(None)
def formula(n,a,b):
    E = [[0]*n for _ in range(n)]
    C = []
    top = 0
    for i,j in combinations(range(n),2):
        top += 1
        E[i][j] = E[j][i] = top
    L = R = {}
    for k in range(2,a+1):
        l,r = {},{}
        for w in range(k-1,n):
            for i in range(n-w):
                j = i+w
                for new,old,inner in ((l,l.get((i,j-1)),R.get((i+1,j))),
                                      (r,r.get((i+1,j)),L.get((i,j-1)))):
                    clause = [E[i][j]]
                    if k > 2:
                        clause.append(-inner)
                    if k == a:
                        C.append(clause)
                    else:
                        top += 1
                        new[i,j] = top
                        C.append(clause+[top])
                        if old is not None:
                            C.append([-old,top])
        L,R = l,r
    P = {(i,j):E[i][j] for i,j in combinations(range(n),2)}
    for k in range(3,b+1):
        Q = {}
        for i in range(n):
            for j in range(i+k-1,n):
                if k == b:
                    end = -E[i][j]
                else:
                    top += 1
                    end = Q[i,j] = top
                for h in range(i+k-2,j):
                    C.append([-P[i,h],-E[h][j],end])
        P = Q
    return E,C,top

def witness(s,E,a,b,labels):
    pos = set(s.get_model())
    n = len(E)
    B = [[u!=v and E[u][v] in pos for v in range(n)] for u in range(n)]
    @lru_cache(None)
    def f(u,v,k):
        if B[u][v]:
            return 0
        if k == 2:
            return 1
        return sum(f(v,h,k-1) for h in range(min(u,v)+1,max(u,v)))
    edges = list(combinations(range(n),2))
    cert = (sum(f(u,v,a) for u,v in edges),sum(f(v,u,a) for u,v in edges),
            sum(all(B[t[i-1]][t[i]] for i in range(b))
                for t in combinations(range(n),b)))
    assert cert == (0,0,0)
    print("WITNESS", (a,b,n), "final tile labels",labels,
          "final blue row masks",[sum(1<<j for j,z in enumerate(r) if z) for r in B],
          "independent certificate",cert,flush=True)
    raise SystemExit

def redmax(B,p):
    n = len(p)
    L = [[1]*n for _ in p]
    R = [[1]*n for _ in p]
    for w in range(1,n):
        for i in range(n-w):
            j = i+w
            L[i][j] = max(L[i][j-1], 0 if B[p[i]][p[j]] else 1+R[i+1][j])
            R[i][j] = max(R[i+1][j], 0 if B[p[i]][p[j]] else 1+L[i][j-1])
    return max(max(map(max,L)),max(map(max,R)))

def signs(B,p):
    return [1 if B[u][v] else -1 for u,v in combinations(p,2)]

def variables(E,positions):
    return [E[u][v] for u,v in combinations(positions,2)]

def signed(xs,sg):
    return [x*y for x,y in zip(xs,sg)]

def contiguous(B,a,b):
    n = len(B)
    E,C,_ = formula(2*n,a,b)
    orders = [tuple((c+d*i)%n for i in range(n))
              for c in range(n) for d in (1,-1)]
    good = [p for p in orders if redmax(B,p)<a]
    cnt = Counter(internal=n*(len(orders)**2-len(good)**2))
    with Minisat22(bootstrap_with=C) as s:
        for cut in range(n):
            A = list(range(cut))+list(range(cut+n,2*n))
            D = list(range(cut,cut+n))
            v1,v2 = variables(E,A),variables(E,D)
            left = [signed(v1,signs(B,p)) for p in good]
            right = [signed(v2,signs(B,p)) for p in good]
            for i,p in enumerate(good):
                for j,q in enumerate(good):
                    s.conf_budget(12000)
                    ok = s.solve_limited(assumptions=left[i]+right[j])
                    if ok:
                        witness(s,E,a,b,p[:cut]+tuple(n+x for x in q)+p[cut:])
                    cnt['UNSAT' if ok is False else 'budget'] += 1
    print("all dihedral tile orders, insert whole second tile at first-tile gap",
          (a,b,2*n),"good individual orders",len(good),"/",len(orders),
          "layouts",dict(cnt),"total",sum(cnt.values()),flush=True)

def timed(s,assumptions,seconds):
    timer = Timer(max(0.01,seconds),s.interrupt)
    timer.start()
    try:
        return s.solve_limited(assumptions=assumptions,expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def symbolic(B,m,a,b,other,allowance):
    # A monotone Boolean grid encodes every shuffle exactly once:
    # O[i,j] means A_i is before D_j. A transition in row i determines
    # A_i's absolute position, and a column transition determines D_j's.
    # Force each tile color conditional on the positions of both endpoints.
    n = len(B)
    E,C,top = formula(n+m,a,b)
    extra = []
    def fresh():
        nonlocal top
        top += 1
        return top
    O = [[fresh() for j in range(m)] for i in range(n)]
    for i in range(n):
        for j in range(m):
            if j+1<m: extra.append([-O[i][j],O[i][j+1]])
            if i+1<n: extra.append([-O[i+1][j],O[i][j]])
    def transition(term):
        y = fresh()
        extra.append([y]+[-x for x in term])
        extra.extend([[-y,x] for x in term])
        return y
    X = [[transition(([-O[i][h-1]] if h else [])+([O[i][h]] if h<m else []))
          for h in range(m+1)] for i in range(n)]
    Y = [[transition(([O[h-1][j]] if h else [])+([-O[h][j]] if h<n else []))
          for h in range(n+1)] for j in range(m)]
    extra.extend(X+Y)
    for k in range(n+m):
        extra.append([X[i][k-i] for i in range(n) if 0<=k-i<=m]+
                     [Y[j][k-j] for j in range(m) if 0<=k-j<=n])
    tiles = [(X,list(range(n)))]
    if other is not None:
        tiles.append((Y,list(range(m))[::other]))
    for slots,p in tiles:
        for i,j in combinations(range(len(p)),2):
            sg = 1 if B[p[i]][p[j]] else -1
            L = len(slots[i])
            for h in range(L):
                for t in range(h,L):
                    extra.append([-slots[i][h],-slots[j][t],sg*E[i+h][j+t]])
    deadline = monotonic()+allowance
    def check_model(s):
        pos = set(s.get_model())
        label = [None]*(n+m)
        for slots,p,offset in ((X,list(range(n)),0),
                               (Y,list(range(m))[::other] if other else list(range(m)),n)):
            for i,row in enumerate(slots):
                h, = [h for h,z in enumerate(row) if z in pos]
                assert label[i+h] is None
                label[i+h] = offset+p[i]
        witness(s,E,a,b,label)
    with Minisat22(bootstrap_with=C+extra) as s:
        ok = timed(s,[],min(5,allowance/5))
        if ok: check_model(s)
        if ok is False:
            print("symbolic all shuffles",(a,b,n+m),"second sign",other,
                  "all",comb(n+m,n),"UNSAT",flush=True)
            return
        i = n//2
        hs = sorted(range(m+1),key=lambda h:min(h,m-h))
        done,unknown = [],[]
        for z,h in enumerate(hs):
            ok = timed(s,[X[i][h]],(deadline-monotonic())/(len(hs)-z))
            if ok: check_model(s)
            (done if ok is False else unknown).append(h)
        size = lambda h: comb(i+h,i)*comb(n-1-i+m-h,n-1-i)
        assert sum(size(h) for h in hs)==comb(n+m,n)
        print("symbolic shuffles",(a,b,n+m),"second sign",other,
              "UNSAT positions h before A_10",sorted(done),
              "layouts excluded",sum(size(h) for h in done),"of",comb(n+m,n),
              "timeout positions",sorted(unknown),flush=True)

def compositions(n,k):
    for cuts in combinations(range(1,n),k-1):
        t = (0,)+cuts+(n,)
        yield tuple(y-x for x,y in zip(t,t[1:]))

def fewruns(B,deadline):
    n = len(B)
    a,b = 10,5
    E,C,_ = formula(2*n,a,b)
    sg = {d:signs(B,list(range(n))[::d]) for d in (1,-1)}
    with Minisat22(bootstrap_with=C) as s:
        for r in range(2,7):
            cnt = Counter()
            calls = 0
            U = list(compositions(n,(r+1)//2))
            V = list(compositions(n,r//2))
            for u,v in product(U,V):
                if monotonic()>deadline:
                    print("runs",r,"partial",dict(cnt),"of",4*len(U)*len(V),flush=True)
                    return
                w = []
                for i,x in enumerate(u):
                    w.extend([0]*x)
                    if i<len(v): w.extend([1]*v[i])
                A = [i for i,z in enumerate(w) if not z]
                D = [i for i,z in enumerate(w) if z]
                va,vd = variables(E,A),variables(E,D)
                for d,e in product((1,-1),repeat=2):
                    key = (u,v,d,e)
                    rev = ((u[::-1],v[::-1],-d,-e) if r%2 else
                           (v[::-1],u[::-1],-e,-d))
                    if key>rev: continue
                    s.conf_budget(3500)
                    ok = s.solve_limited(assumptions=signed(va,sg[d])+signed(vd,sg[e]))
                    if ok:
                        it = [iter(range(n)[::d]),iter(range(n,2*n)[::e])]
                        witness(s,E,a,b,[next(it[z]) for z in w])
                    cnt['UNSAT' if ok is False else 'budget'] += 1+(key!=rev)
                    calls += 1
            assert sum(cnt.values())==4*len(U)*len(V)
            print("all stable shuffles with",r,"runs, starting A, both signs",
                  dict(cnt),"symmetry representatives",calls,flush=True)

B19 = tile([7,5,7],[[0,31,31,0,31,0,31],[85]*5])
B20 = tile([5]*4,[[16,31,16,31,31],[30,30,24,26,0],[31,13,13,13,13]])
contiguous(B19,12,4)
contiguous(B20,10,5)
symbolic(B20,7,7,5,None,36)
fewruns(B20,start+156)
for k,sign in enumerate((1,-1)):
    symbolic(B20,20,10,5,sign,max(2,(start+279-monotonic())/(2-k)))
```
