```python
from itertools import combinations
from functools import cache
from threading import Timer
from time import monotonic
from math import comb
from pysat.solvers import Solver
from pysat.card import ITotalizer

# Search p=28 by first finding a *sharp lower witness* for the
# already-excluded p=none branch: an avoiding none-prefix on 27.
# On its middle M=[3,27], K=right AP6 maxima, G=right AP8 maxima,
# L=left AP7 minima. The 28th vertex must be red to all of L because
# 2-28 is blue. With the canonical rows G,K,L, the ONLY possible
# red MC4s not already excluded are x-a-b-28-x with x,b in L.
start = monotonic()
n = 25
V = range(n)
edges = list(combinations(V,2))
E = {ab:i+1 for i,ab in enumerate(edges)}
def bits(z):
    while z:
        a = z & -z
        yield a.bit_length()-1
        z ^= a

def readrows(text):
    rows = [int(x,16) for x in text.split()]
    return [sum(1<<j for j in range(len(rows)) if j!=i and
                (rows[min(i,j)]>>(abs(i-j)-1))&1) for i in range(len(rows))]

old = readrows("1253f80 1efe000 69efe0 7ffe80 1a7ff8 1fff80 fffc0 34fff 3fec0 1ffe0 fff0 7f00 3fb0 1fc0 fe0 4b0 258 12c 96 4b 0 0 0 0 0 0 0")
small = readrows("2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0 0")
mask = (1<<n)-1

def stats(R):
    blue = [mask^r^(1<<i) for i,r in enumerate(R)]
    t = [(blue[j]&((1<<j)-1)).bit_length()-1 for j in V]
    for m in range(3,10):
        ev = [0]*n
        pool = 0
        if m%2:
            for j,i in enumerate(t):
                if i>=0: ev[i] |= 1<<j
            t = [n]*n
            for i in reversed(V):
                z = blue[i] & pool
                if z: t[i] = (z&-z).bit_length()-1
                pool |= ev[i]
            if m==5: W = sum(1<<i for i in V if t[i]!=n)
            if m==7: L = sum(1<<i for i in V if t[i]!=n)
        else:
            for i,j in enumerate(t):
                if j!=n: ev[j] |= 1<<i
            t = [-1]*n
            for j in V:
                t[j] = (blue[j]&pool).bit_length()-1
                pool |= ev[j]
            if m==6: K = sum(1<<i for i in V if t[i]>=0)
            if m==8: G = sum(1<<i for i in V if t[i]>=0)
    if min(t)!=n or not W&~L: return None
    def conflicts(F):
        count = pairs = 0
        for a in bits(F):
            ends = 0
            for b in bits(R[a]>>(a+1)<<(a+1)):
                z = (R[b]&F)>>(b+1)<<(b+1)
                ends |= z
                count += z.bit_count()
            pairs += ends.bit_count()
        return pairs,count
    return K,G,L,conflicts(K),conflicts(L)

def build(R,K,G,L):
    A = [G<<2,K<<2]+[(r<<2)|((G>>i)&1)|(((K>>i)&1)<<1) for i,r in enumerate(R)]
    for i in bits(L): A[i+2] |= 1<<27
    return A+[L<<2]

def certify(A):
    B = [[(A[i]>>j)&1 for j in range(28)] for i in range(28)]
    assert all(B[i][j]==B[j][i] for i,j in combinations(range(28),2))
    reds,blues = [0,0],[0,0]
    for a,b,c,d in combinations(range(28),4):
        reds[d==27] += B[a][b]&B[b][c]&B[c][d]&B[a][d]
    for a,b,c,d,e,f,g,h,i in combinations(range(28),9):
        blues[i==27] += not (B[a][i] or B[b][i] or B[b][h] or B[c][h] or
                              B[c][g] or B[d][g] or B[d][f] or B[e][f])
    def endpoints(m,limit):
        ends = set()
        for u in combinations(range(2,limit),m):
            w = [u[-1-k//2] if k%2==0 else u[k//2] for k in range(m)]
            if all(not B[x][y] for x,y in zip(w,w[1:])): ends.add(u[-1])
        return ends
    kh = endpoints(6,27)
    kh28 = endpoints(6,28)
    assert all(B[1][x] for x in kh) and min(x for x in kh28 if not B[1][x])==27
    print("HEX28"," ".join(format(a>>(i+1),"x") for i,a in enumerate(A)),
          "prefix/through-28 MC4",reds,"AP9",blues,
          "prefix H6",sorted(x+1 for x in kh),
          "red edge counts prefix/full",sum(sum(row[:27]) for row in B[:27])//2,
          sum(map(sum,B))//2,flush=True)
    assert reds[0]==0 and blues==[0,0]
    return reds[1]

def lift(A,lab):
    return tuple(sum(1<<j for j,y in enumerate(lab) if A[x]>>y&1) for x in lab)

hintbank = {}
best = None
def record(R,st,source):
    global best
    K,G,L,k,l = st
    key = (k[0]+l[0], k[0],l[1])
    if key not in hintbank:
        hintbank[key] = R
    if k[0]==0 and (best is None or (l[0],l[1])<best[:2]):
        best = (*l,build(R,K,G,L),R)
        print("none-prefix found",source,"K/G/L sizes",*(x.bit_count() for x in (K,G,L)),
              "last-row conflicting pairs/copies",l,flush=True)

probed = valid = 0
for A,drops in ((small,False),(old,True)):
    for shift in range(len(A)):
        for sign in (1,-1):
            order = [(shift+i*sign)%len(A) for i in range(len(A))]
            choices = combinations(range(27),2) if drops else ((i,) for i in range(24))
            for choice in choices:
                if drops: lab = [x for i,x in enumerate(order) if i not in choice]
                else: lab = [x for i,x in enumerate(order) for _ in range(1+(i==choice[0]))]
                R = lift(A,lab)
                st = stats(R)
                probed += 1
                if st:
                    valid += 1
                    record(R,st,"ordered lift")
print("ordered middle probes",probed,"AP9-free with terminal H6 witness",valid,
      "best seed keys",sorted(hintbank)[:5],flush=True)

C = []
nv = len(E)
def fresh():
    global nv
    nv += 1
    return nv
def no(x): return not x if type(x) is bool else -x
def add(*xs):
    if not any(x is True for x in xs): C.append([x for x in xs if x is not False])
def both(x,y):
    if x is False or y is False: return False
    if x is True: return y
    if y is True: return x
    z = fresh()
    add(-z,x); add(-z,y); add(z,no(x),no(y))
    return z
def gate(old,x,y):
    if old is False: return both(x,y)
    if old is True or x is False or y is False: return old
    z = fresh()
    add(no(old),z); add(no(x),no(y),z); add(-z,old,x); add(-z,old,y)
    return z

@cache
def path(m,a,b):
    if b-a+1<m: return False
    if m==1: return True
    if m%2: old,inner = path(m,a,b-1),path(m-1,a+1,b)
    else: old,inner = path(m,a+1,b),path(m-1,a,b-1)
    z = gate(old,-E[a,b],inner)
    if m>=3: add(no(z),path(m-2,a,b))
    return z

K = [path(6,0,j) for j in V]
G = [path(8,0,j) for j in V]
L = [path(7,j,n-1) for j in V]
add(*(both(path(5,j,n-1),no(L[j])) for j in V))
for a,b in E: add(E[a,b],no(path(8,a+1,b)))
for a,b,c,d in combinations(V,4): add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
D = {}
bad = []
for a,c in E:
    if c-a<2: continue
    z = D[a,c] = fresh()
    for b in range(a+1,c): add(-E[a,b],-E[b,c],z)
    for b in range(a): add(-z,-E[b,a],-E[b,c])
    for b in range(c+1,n): add(-z,-E[a,b],-E[c,b])
    add(-z,no(K[a]),no(K[c]))
    b = both(both(L[a],L[c]),z)
    if b is not False: bad.append(b)
side = [fresh() for _ in V]
for a,b in E:
    add(-E[a,b],no(K[b]),side[a])
    add(-E[a,b],no(K[a]),-side[b])
it = ITotalizer(lits=bad,ubound=40,top_id=nv)
nv = it.top_id
C.extend(it.cnf.clauses)
rhs = list(it.rhs)
it.delete()

def timed(s,ass,t):
    tm = Timer(max(.01,t),s.interrupt)
    tm.start()
    try: return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally: tm.cancel(); tm.join(); s.clear_interrupt()

print("symbolic middle",nv,len(C),"target",len(bad),"possible bad L pairs",flush=True)
with Solver(name="mcb",bootstrap_with=C) as s:
    def capture(source):
        pos = set(s.get_model())
        R = tuple(sum(1<<j for j in V if j!=i and E[min(i,j),max(i,j)] in pos) for i in V)
        st = stats(R)
        assert st and st[3]==(0,0)
        record(R,st,source)
        return st[4][0]
    # Relax hints by deleting failed assumption cores. Every candidate
    # satisfying the base is an unrestricted avoiding none-prefix on 27.
    for key in sorted(hintbank)[:30]:
        if monotonic()-start>49 or (best and best[0]==0): break
        R = hintbank[key]
        ass = [v if R[a]>>b&1 else -v for (a,b),v in E.items()]
        s.set_phases(ass)
        while ass and monotonic()-start<49:
            ans = timed(s,ass,.8)
            if ans is True: capture("relaxed hint"); break
            if ans is None: break
            core = set(s.get_core() or [])
            assert core
            ass = [x for x in ass if x not in core]
    limits = [40,20,10,5,3,2,1,0]
    if best is None: limits.insert(0,None)
    lower = 0
    for limit in limits:
        if best and (best[0]==0 or (limit is not None and limit>=best[0])): continue
        if limit is not None and limit<lower: continue
        left = 246-(monotonic()-start)
        if left<=0: break
        if best:
            R = best[3]
            s.set_phases([v if R[a]>>b&1 else -v for (a,b),v in E.items()])
        ans = timed(s,[] if limit is None else [-rhs[limit]],min(left,24 if limit!=0 else 60))
        print("unrestricted upper bound on conflicting L-pairs",limit,"result",ans,
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is True: capture("unrestricted")
        if ans is False and limit is not None:
            lower = limit+1
            s.add_clause([rhs[limit]])
    if best and best[0]>lower and monotonic()-start<240:
        limit = min(40,best[0]-1)
        ans = timed(s,[-rhs[limit]],245-(monotonic()-start))
        print("final improvement probe",limit,ans,flush=True)
        if ans is True: capture("final improvement")

if best is not None:
    cnt = certify(best[2])
    assert cnt==best[1]
    print("verified N=27 no-hit witness; p=28 construction has",
          best[0],"conflicting L-pairs and",cnt,"red MC4s; exact N=28 witness",cnt==0,
          flush=True)
else:
    print("no verified no-hit witness at N=27 in this run",flush=True)
```
