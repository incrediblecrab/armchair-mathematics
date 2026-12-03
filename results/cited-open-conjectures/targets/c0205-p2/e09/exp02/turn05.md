```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from time import monotonic

import numpy as np
from scipy.optimize import linear_sum_assignment as lsa

n = 22
V = range(n)
F = (1 << n) - 1
E = [(i,j) for i in V for j in V
     if ((i < 4) != (j < 4)) or 4 <= i < j <= i+6]
m = len(E)
ALL = (1 << m) - 1
src = [sum(1 << e for e,(i,j) in enumerate(E) if i == v) for v in V]
dst = [sum(1 << e for e,(i,j) in enumerate(E) if j == v) for v in V]
raw = (18928,1318928,327728,20720,2024,3904,7552,8709,24072,45058,98307,
       237568,172033,475136,753664,3932160,917508,3670018,3670017,3145740,2097159,15)
P0 = sum(1 << e for e,(i,j) in enumerate(E) if raw[i] >> j & 1)
rng = Random(261014979)
start = monotonic()

def bits(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a ^= b

def crossing(L,R):
    a = b = 0
    for i in bits(L):
        a |= src[i]
    for j in bits(R):
        b |= dst[j]
    return a & b

def array(P):
    B = np.eye(n,dtype=bool)
    rows = [1 << i for i in V]
    cols = rows.copy()
    for e in bits(P):
        i,j = E[e]
        B[i,j] = True
        rows[i] |= 1 << j
        cols[j] |= 1 << i
    return B,rows,cols

def critical(B,r,c,i,j):
    if min(r[i],c[j]) == 5:
        return True
    b = 46-r[i]-c[j]
    if b < 19:
        return False
    H = B[~B[:,j]][:,~B[i]]
    u,v = lsa(H,maximize=True)
    return b-int(H[u,v].sum()) >= 19

@lru_cache(maxsize=128)
def parent_data(P):
    B,rows,cols = array(P)
    r = [z.bit_count() for z in rows]
    c = [z.bit_count() for z in cols]
    old = []
    for e in bits(P):
        i,j = E[e]
        rects = []
        if r[i] == 5:
            rects.append((1<<i,(F^rows[i]) | (1<<j)))
        if c[j] == 5:
            rects.append(((F^cols[j]) | (1<<i),1<<j))
        if not rects:
            I,J = list(bits(F^cols[j])),list(bits(F^rows[i]))
            H = B[np.ix_(I,J)]
            u,v = lsa(H,maximize=True)
            match = {J[b]:I[a] for a,b in zip(u,v) if H[a,b]}
            L = sum(1 << t for t in I if t not in match.values())
            Z = 0
            todo = L
            while todo:
                b = todo & -todo
                todo ^= b
                new = rows[b.bit_length()-1] & (F^rows[i]) & ~Z
                Z |= new
                for y in bits(new):
                    x = match[y]
                    if not (L>>x & 1):
                        L |= 1<<x
                        todo |= 1<<x
            rects.append((L | (1<<i), ((F^rows[i]) & ~Z) | (1<<j)))
        hit = []
        for L,R in rects:
            assert L.bit_count()+R.bit_count() == 19 and not L&R
            z = crossing(L,R)
            assert z&P == 1<<e
            hit.append(z^ (1<<e))
        old.append((e,hit))
    return B,r,c,old,tuple(bits(ALL^P))

def optimize(P,B,r,c):
    forced = tuple(h for h in range(4) if not critical(B,r,c,h,h))
    low = np.equal(r,5)[:,None] & np.equal(c,5)[None,:]
    C = np.where(B,low,64)
    for h in forced:
        C[h,:] = 64
        C[h,h] = int(low[h,h])
    u,p = lsa(C)
    cost = int(C[u,p].sum())
    orig = int(low.trace())
    assert cost <= orig
    rh = sum(1<<i for i in V if r[i]>5)
    ch = sum(1<<i for i in V if c[i]>5)
    key = cost,-rh.bit_count()-ch.bit_count(),-P.bit_count()
    return key,P,tuple(map(int,p)),forced,orig,rh,ch

B0,r0,c0,_,missing0 = parent_data(P0)
best = optimize(P0,B0,r0,c0)
assert best[0] == (6,-17,-100)
archive = {(best[5],best[6]):best}
stage = "initial"
counts = Counter()
joint = Counter()
def record(g):
    global best
    joint[g[4],g[0][0]] += 1
    if g[0] < best[0]:
        best = g
        print("record",stage,"original,cost",g[4],g[0][0],
              "high sides",-g[0][1],"arcs",-g[0][2],flush=True)
    if g[0][0] > best[0][0]+2:
        return
    z = (g[5],g[6])
    if z in archive:
        if g[0] <= archive[z][0] and (g[0]<archive[z][0] or rng.random()<0.20):
            archive[z] = g
    else:
        archive[z] = g
        if len(archive)>90:
            worst = max(rng.sample(list(archive),10),key=lambda a:archive[a][0])
            del archive[worst]

# Enumerate minimal subgraphs of P + extras retaining ALL extras.
# The unique increasing order of old-edge deletions prevents double counting.
def explore(P,extras,threshold=None,cap=None):
    Bp,rp,cp,old,_ = parent_data(P)
    B,r,c = Bp.copy(),rp.copy(),cp.copy()
    q = sum(1<<e for e in extras)
    for e in extras:
        i,j = E[e]
        B[i,j] = True
        r[i] += 1
        c[j] += 1
    if threshold is not None:
        # Even with no forced diagonals, this supergraph must admit a matching
        # of sufficiently low cost: deleting entries can only worsen this bound.
        low = np.equal(r,5)[:,None] & np.equal(c,5)[None,:]
        C = np.where(B,low,64)
        u,v = lsa(C)
        if int(C[u,v].sum())>threshold:
            counts["relaxed matching rejection"] += 1
            return
    poss = [e for e,hit in old if all(z&q for z in hit)]
    if not poss:
        return
    visits = 0
    def dfs(A,opts,locked):
        nonlocal visits
        if cap is not None and visits>=cap:
            return
        visits += 1
        if threshold is not None and sum(x>5 for x in r+c) < n-threshold:
            return
        free = [e for e in opts if not critical(B,r,c,*E[e])]
        if not free:
            if all(critical(B,r,c,*E[e]) for e in locked):
                g = optimize(A,B,r,c)
                if threshold is None or g[0][0]<=threshold:
                    record(g)
            return
        for t,e in enumerate(free):
            i,j = E[e]
            B[i,j] = False
            r[i] -= 1
            c[j] -= 1
            dfs(A^(1<<e),free[t+1:],locked+free[:t])
            r[i] += 1
            c[j] += 1
            B[i,j] = True
            if cap is not None and visits>=cap:
                break
    dfs(P|q,poss,list(extras))
    counts["DFS nodes"] += visits

print("anchor: admissible arcs",m,"present",P0.bit_count(),"missing",len(missing0),
      "exact (original,cost)",(best[4],best[0][0]),flush=True)
for d in (1,2):
    stage = "exact radius "+str(d)
    joint.clear()
    counts.clear()
    tested = 0
    for extra in combinations(missing0,d):
        explore(P0,extra)
        tested += 1
    print(stage,"added sets",tested,"distinct minimal digraphs",sum(joint.values()),
          "(original,cost):count",sorted(joint.items()),dict(counts),flush=True)

stage = "three-added-arc near-miss screen"
gain = {}
for e in missing0:
    i,j = E[e]
    gain[e] = ((1<<i) if r0[i]==5 else 0) | ((1<<(n+j)) if c0[j]==5 else 0)
counts.clear()
joint.clear()
tested = 0
complete = True
for a,b,c in combinations(missing0,3):
    if tested%2048==0 and monotonic()-start>112:
        complete = False
        break
    tested += 1
    if (gain[a]|gain[b]|gain[c]).bit_count()+17<21:
        counts["degree rejection"] += 1
        continue
    explore(P0,(a,b,c),threshold=1)
    if not best[0][0]:
        complete = False
        break
print(stage,"complete",complete,"triples tested",tested,"cost <= 1",
      sorted(joint.items()),dict(counts),flush=True)

stage = "guided exchanges"
joint.clear()
counts.clear()
trials = 0
while monotonic()-start<222 and best[0][0]:
    trials += 1
    if rng.random()<0.23:
        g = best
    elif rng.random()<0.24:
        g = rng.choice(list(archive.values()))
    else:
        g = min(rng.choices(list(archive.values()),k=5),key=lambda t:t[0])
    _,P,p,forced,orig,rh,ch = g
    _,_,_,_,missing = parent_data(P)
    ll = [i for i in V if not (rh>>i&1 or ch>>p[i]&1)]
    t = rng.choice(ll)
    mode = rng.randrange(5)
    d = rng.choice((2,3,3,4,4,5,6,7,9))
    donor = rng.choice(list(archive.values()))[1]
    sel = []
    arow,acol = (0,0)
    for _ in range(d):
        options = rng.sample(missing,16)
        def val(e):
            i,j = E[e]
            lowi = int(not ((rh|arow)>>i&1))
            lowj = int(not ((ch|acol)>>j&1))
            focus = (i==t or j==p[t])
            if mode==0:
                return rng.random()+0.55*(lowi+lowj)+0.4*focus
            if mode==1:
                return rng.random()+0.75*(donor>>e&1)+0.2*(lowi+lowj)
            if mode==2:
                return rng.random()+0.75*focus+0.35*(lowi+lowj)
            if mode==3:
                return rng.random()+0.3*(lowi+lowj)+0.4*(i>=4 and j>=4)
            return rng.random()
        e = max((x for x in options if x not in sel),key=val)
        sel.append(e)
        i,j = E[e]
        arow |= 1<<i
        acol |= 1<<j
    explore(P,sel,cap=180)
print(stage,"supergraphs",trials,"minimal completions counted with repetitions",
      sum(joint.values()),"cost hist",
      sorted(Counter({b:sum(v for (o,k),v in joint.items() if k==b)
                      for o,b in joint}).items()),"improved by rematching",
      sum(v for (o,b),v in joint.items() if b<o),flush=True)

key,P,p,forced,orig,rh,ch = best
_,rows,cols = array(P)
before = tuple(z^(1<<i) for i,z in enumerate(rows))
A = tuple(sum(1<<j for j in V if i!=j and rows[i]>>p[j]&1) for i in V)
T = tuple(sum(1<<i for i in V if A[i]>>j&1) for j in V)
cuts = [sum(1<<i for i in s) for d in range(4) for s in combinations(V,d)]
def reach(a,i,live):
    seen = todo = 1<<i
    while todo:
        b = todo & -todo
        new = a[b.bit_length()-1] & live & ~seen
        todo = (todo^b)|new
        seen |= new
    return seen

for s in cuts:
    live = F^s
    i = (live&-live).bit_length()-1
    assert reach(A,i,live)==reach(T,i,live)==live
cert = []
for i in V:
    for j in bits(A[i]):
        temp = list(A)
        temp[i] ^= 1<<j
        if temp[i].bit_count()==3:
            s = temp[i]
        elif T[j].bit_count()==4:
            s = T[j]^(1<<i)
        else:
            s = next(s for s in cuts if not s&((1<<i)|(1<<j))
                     and not reach(temp,i,F^s)>>j&1)
        assert s.bit_count()<=3 and not s&((1<<i)|(1<<j))
        assert not reach(temp,i,F^s)>>j&1
        cert.append((i,j,s))
ll = tuple(i for i in V if A[i].bit_count()==T[i].bit_count()==4)
assert len(ll)==key[0]
print("best (original,cost)",(orig,key[0]),"high rows,columns",rh.bit_count(),ch.bit_count(),
      "forced",forced,"forced high-high",sum(bool((rh&ch)>>i&1) for i in forced),
      "original outmasks",before,"matching",p,"contracted outmasks",A)
print("passed deletion sets",len(cuts),"arcs with verified witnesses",len(cert),
      "(4,4) labels",ll)
if key[0]<=1:
    print("witnesses (tail,head,S bitmask)",cert)
```
