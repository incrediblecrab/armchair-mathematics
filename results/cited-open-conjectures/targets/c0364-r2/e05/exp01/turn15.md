```python
from itertools import permutations
from collections import Counter
from functools import lru_cache
from math import gcd
import time
import numpy as np

start = time.monotonic()
sites = [(i,j) for i in range(8) for j in range(8-i)]
ix = {p:i for i,p in enumerate(sites)}
inside = [i for i,(u,v) in enumerate(sites) if min(u,v,7-u-v)>0]
rh = []
for (a,b),(c,d) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for u,v in sites:
        Q = [(u+a,v+b),(u+c,v+d),(u,v),(u+a+c,v+b+d)]
        if all(z in ix for z in Q):
            rh.append([ix[z] for z in Q])
rh = np.array(rh)
def slack(h):
    return h[rh[:,0]]+h[rh[:,1]]-h[rh[:,2]]-h[rh[:,3]]
Af = slack(np.eye(36,dtype=np.int64))
A = Af[:,inside]
dirs = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
inc = []
for p in inside:
    I = np.flatnonzero((rh[:,:2]==p).any(axis=1))
    other = np.where(rh[I,0]==p,rh[I,1],rh[I,0])
    dx = np.array([sites[j] for j in other])-sites[p]
    inc.append([I[next(j for j,v in enumerate(dx) if tuple(v)==z)] for z in dirs])
inc = np.array(inc)
assert not (np.array(dirs).T@Af[inc]).any()

# Exactly the supports of a nonnegative balanced system on the six rays:
# unions of opposite pairs and alternating triples.  The implication table
# only supplies necessary conditions on a global hive, so it is safe on walls.
parts = [9,18,36,21,42]
allowed = {0}
for b in parts:
    allowed |= {a|b for a in allowed}
pow3 = 3**np.arange(6)
local = np.full((729,6),-1,dtype=np.int8)
for k in range(729):
    a = (k//pow3)%3   # 0 unknown; 1 tight; 2 positive
    z = sum((1<<j) for j in range(6) if a[j]==1)
    p = sum((1<<j) for j in range(6) if a[j]==2)
    ok = [m for m in allowed if not(m&z) and (m&p)==p]
    if ok:
        local[k] = [2 if all(m&(1<<j) for m in ok)
                    else 1 if not any(m&(1<<j) for m in ok) else 0 for j in range(6)]

def closure(st):
    st = st.copy()
    while True:
        move = local[st[inc]@pow3]
        if (move<0).any():
            return None
        new = st.copy()
        np.bitwise_or.at(new,inc.ravel(),move.ravel())
        if (new==3).any():
            return None
        if np.array_equal(new,st):
            return st
        st = new

def bits(x):
    return int.from_bytes(np.packbits(x,bitorder='little').tobytes(),'little')

@lru_cache(maxsize=60000)
def fullrank(mask):
    ids = [j for j in range(63) if mask>>j&1]
    if len(ids)<15:
        return False
    # Hadamard bound 2^15 < 65537 for every maximal minor.
    M = A[ids].T.copy()%65537
    k = 0
    for j in range(len(ids)):
        nz = np.flatnonzero(M[k:,j])
        if not len(nz):
            continue
        i = k+int(nz[0])
        M[[k,i]] = M[[i,k]]
        v = (M[k]*pow(int(M[k,j]),-1,65537))%65537
        M = (M-M[:,j,None]*v)%65537
        M[k] = v
        k += 1
        if k==15:
            return True
    return False

loc = {sites[j]:i for i,j in enumerate(inside)}
sym = []
for pm in permutations(range(3)):
    f = []
    for j in inside:
        a,b = sites[j]
        v = (a,b,7-a-b)
        f.append(loc[v[pm[0]],v[pm[1]]])
    sym.append(f)
sym = np.array(sym)
def canonical(r):
    return min(map(tuple,r[sym].tolist()))

# Enumerate possible higher-order vertex residues directly in the torus.
# At a rational vertex let f=h mod Z on the 15 interior sites, zero on
# the boundary. All tight rhombi satisfy A_i f=0 mod Z. Search by support
# of f, independent of boundary size, repeated-part pattern, and denominator.
# P*y+a/t (mod 1) parametrizes all remaining solutions, with free torus
# coordinates y. A mandatory tight row eliminates one torus coordinate.
def eg(a,b):
    if b==0:
        return abs(a),1 if a>0 else -1,0
    g,x,y = eg(b,a%b)
    return g,y,x-(a//b)*y

def eliminate(c):
    d = len(c)
    U = np.eye(d,dtype=np.int64)
    j = int(np.flatnonzero(c)[np.argmin(abs(c[c!=0]))])
    U[:,[0,j]] = U[:,[j,0]]
    w = c@U
    for j in range(1,d):
        if not w[j]:
            continue
        a,b = int(w[0]),int(w[j])
        g,x,y = eg(a,b)
        U[:,[0,j]] = U[:,[0,j]]@np.array([[x,-b//g],[y,a//g]],dtype=np.int64)
        w[0],w[j] = g,0
    if w[0]<0:
        U[:,0] *= -1
    w = c@U
    assert w[0]>0 and not w[1:].any()
    return int(w[0]),U

@lru_cache(maxsize=40000)
def leaf(t,r0):
    r = np.array(r0,dtype=np.int64)
    s = (A@r)%t
    st = closure(np.where(s>0,2,0).astype(np.int8))
    if st is None or not fullrank(bits(st!=2)):
        return 'impossible'
    lo = s.copy()
    lo[(st==2)&(s==0)] = t
    # A true vertex must make every coloop of the eligible normals tight.
    # This can force further positive slacks; iterate to a fixed point.
    while True:
        mask = bits(st!=2)
        co = [j for j in np.flatnonzero(st==0) if not fullrank(mask^(1<<int(j)))]
        if not co:
            break
        st[co] = 1
        st = closure(st)
        if st is None or not fullrank(bits(st!=2)):
            return 'impossible'
    lo[(st==2)&(s==0)] = t
    ids = np.flatnonzero(r)
    count = 0
    for i in range(0,1<<len(ids),512):
        K = np.arange(i,min(i+512,1<<len(ids)))[:,None]
        v = np.tile(-r,(len(K),1))
        v[:,ids] += t*((K>>np.arange(len(ids)))&1)
        count += int(((v@A.T+lo)>=0).all(axis=1).sum())
        if count>=4:
            return 'four'
    return 'needs_slack_sieve'

class Budget(Exception):
    pass

def search(mask,limit,deadline):
    I = np.flatnonzero([(mask>>j)&1 for j in range(15)])
    P = np.eye(15,dtype=np.int64)[:,I]
    rows = (A[:,I]!=0).sum(axis=1)
    st = closure(np.where(rows==1,2,0).astype(np.int8))
    residues = set()
    nodes = 0
    def rec(P,a,t,st):
        nonlocal nodes
        nodes += 1
        if nodes>limit or time.monotonic()>deadline or t>10**6 or abs(P).max(initial=0)>2000:
            raise Budget
        if ((~P[I].any(axis=1))&(a[I]==0)).any():
            return
        R,c = A@P,(A@a)%t
        d = P.shape[1]
        bad = (~R.any(axis=1))&(c!=0)
        if (bad&(st==1)).any():
            return
        if (bad&(st==0)).any():
            st = st.copy()
            st[bad] = 2
        st = closure(st)
        if st is None or not fullrank(bits(st!=2)):
            return
        if d==0:
            if t>2:
                residues.add((t,canonical(a)))
            return
        # A rank-15 tight set detects each nonzero displacement P*y.
        # Branch on the first actually tight row detecting a sparse direction.
        avail = (st!=2)&R.any(axis=1)
        must = np.flatnonzero((st==1)&avail)
        if len(must):
            choices = [int(must[np.min(abs(R[must])+10000*(R[must]==0),axis=1).argmin()])]
        else:
            ids = np.flatnonzero(avail)
            if not len(ids):
                return
            Q = R[ids]
            cnt = (Q!=0).sum(axis=0)
            j = int(cnt.argmin())
            choices = ids[Q[:,j]!=0]
            for i in range(d):
                for j in range(i):
                    for sign in (-1,1):
                        z = Q[:,i]+sign*Q[:,j]
                        k = np.count_nonzero(z)
                        if k<len(choices):
                            choices = ids[z!=0]
            choices = sorted(map(int,choices),key=lambda j:np.count_nonzero(R[j]))
        st = st.copy()
        for j in choices:
            s2 = st.copy()
            s2[j] = 1
            g,U = eliminate(R[j])
            B = P@U
            for k in range(g):
                den = t*g
                aa = (g*a+B[:,0]*(k*t-int(c[j])))%den
                q = gcd(den,int(np.gcd.reduce(aa)))
                aa,den = aa//q,den//q
                assert (A[j]@aa)%den==0 and not (A[j]@B[:,1:]).any()
                rec(B[:,1:],aa,den,s2)
            st[j] = 2
    try:
        if st is not None:
            rec(P,np.zeros(15,dtype=np.int64),1,st)
        return True,residues,nodes
    except Budget:
        return False,residues,nodes

todo = set(range(1,1<<15))
cases = []
while todo:
    m = min(todo)
    orbit = {sum(1<<int(j) for i,j in enumerate(f) if m>>i&1) for f in sym}
    todo.difference_update(orbit)
    cases.append((m,len(orbit)))
cases.sort(key=lambda q:(q[0].bit_count(),q[0]))
stats,byorder = Counter(),Counter()
openres = set()
budgets = []
for h in range(1,16):
    batch = [(m,n) for m,n in cases if m.bit_count()==h]
    localstats = Counter()
    for m,n in batch:
        if time.monotonic()-start>273:
            break
        ok,rr,nodes = search(m,450,start+275)
        stats['torus_nodes'] += nodes
        openhere = False
        for t,r in rr:
            v = leaf(t,r)
            byorder[t,v] += 1
            if v=='needs_slack_sieve':
                openres.add((t,r))
                openhere = True
        outcome = 'budget' if not ok else 'rounding_needed' if openhere else 'eliminated'
        localstats[outcome] += n
        stats[outcome] += n
        if not ok:
            budgets.append(m)
    print('fractional support size',h,'of',sum(n for _,n in batch),
          'weighted counts',dict(localstats),'elapsed',round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>273:
        break
print('Global rank-seven boundary sieve, denominators >2; totals',dict(stats),
      'vertex residues by denominator and exact filter',dict(byorder),
      'distinct residues needing stronger rounding',len(openres),'first',sorted(openres)[:10],
      'budget orbit count',len(budgets),'first budget masks',budgets[:15],
      'elapsed',round(time.monotonic()-start,1),flush=True)
```
