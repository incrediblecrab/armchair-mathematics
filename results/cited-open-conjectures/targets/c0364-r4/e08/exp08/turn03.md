```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.solvers import Solver

n = 8
l0 = np.array([5,3,2,1,0,0,0,0])
d0 = np.array([2,2,1,1,1,0,0,0])
def two(w,x):
    a = np.zeros((n,n),dtype=int)
    a[:,0] = x
    a[:,1] = w-a[:,0]
    return a
def slack(l,a):
    r,c = a.cumsum(1),a.cumsum(0)
    return np.r_[l[:-1]-l[1:],l[-1:],a.ravel(),
                 (l[:-1,None]-l[1:,None]+np.pad(r[:-1,:-1],((0,0),(1,0)))-r[1:]).ravel(),
                 (np.pad(c[:-1,:-1],((1,0),(0,0)))-c[:,1:]).ravel()]

Z = two(2*d0,[4,1,0,2,1,0,0,0])
S = slack(2*l0,Z)
base = [two(d0,x) for x in product(*(range(v+1) for v in d0)) if sum(x)==4
        and min(slack(l0,two(d0,x)))>=0]
Y = np.array([slack(l0,a) for a in base])
low = slack(l0,two(d0,[2,0,0,1,1,0,0,0]))
keys,inn,arr,G = [],[],[],[]
for p,q in product(range(9),repeat=2):
    for j in range(max(0,p+q-8),min(p,q)+1):
        l = (np.arange(n)<p).astype(int)
        a = np.zeros((n,n),dtype=int)
        a[list(range(j))+list(range(p,p+q-j)),range(q)] = 1
        keys.append((p,q,j)); inn.append(l); arr.append(a); G.append(slack(l,a))
G = np.array(G)
assert len(base)==6 and G.min()==0 and G.max()==2
N = len(G)

def tableaux(l,m,v,cap):
    cells = [(r,c) for r in range(n) for c in range(int(v[r]),int(l[r]),-1)]
    a = np.zeros((n,n),dtype=int)
    used, board, out = [0]*n, {}, []
    def visit(i):
        if i==len(cells):
            assert list(m)==used
            out.append(a.copy())
            return
        r,c = cells[i]
        for k in range(board.get((r-1,c),-1)+1,min(r,board.get((r,c+1),n-1))+1):
            if used[k]>=m[k] or (k and used[k]>=used[k-1]):
                continue
            board[r,c]=k; used[k]+=1; a[r,k]+=1
            visit(i+1)
            del board[r,c]; used[k]-=1; a[r,k]-=1
            if cap and len(out)>=cap:
                return
    visit(0)
    return out

# Arbitrary positive multiplicities reduce to 0,1,2: witness validity only
# requires positive slack totals >= max(0,G_h-floor(S/2)), at most 2.
# Truncation thus preserves the witness. Any low tableau, four tableaux,
# or collinear triple at the truncation obstructs all positive extensions.
sol = Solver(name='g4')
TRUE = 2*N+1
sol.add_clause([TRUE])
for i in range(N):
    sol.add_clause([-(N+i+1),i+1])
last = TRUE
def fresh():
    global last
    last+=1
    return last

@lru_cache(None)
def andgate(a,b):
    if a==-TRUE or b==-TRUE or a==-b: return -TRUE
    if a==TRUE or a==b: return b
    if b==TRUE: return a
    z = fresh()
    sol.add_clause([-z,a]); sol.add_clause([-z,b]); sol.add_clause([z,-a,-b])
    return z

patterns, pids, which = [],{},[]
for row in G.T:
    pat = tuple((k+1+shift,int(row[k])) for k in np.flatnonzero(row) for shift in (0,N))
    if pat not in pids:
        pids[pat]=len(patterns); patterns.append(pat)
    which.append(pids[pat])
prefix = [[0]+np.cumsum([v for _,v in pat],dtype=int).tolist() for pat in patterns]

@lru_cache(None)
def ge(pid,i,t):
    if t<=0: return TRUE
    if prefix[pid][i]<t: return -TRUE
    x,w = patterns[pid][i-1]
    a = ge(pid,i-1,t)
    b = andgate(x,ge(pid,i-1,t-w))
    return -andgate(-a,-b)

def atoms(bounds):
    return {ge(which[s],len(patterns[which[s]]),int(bounds[s]))
            for s in np.flatnonzero(bounds>0)}

rounds = Counter()
certs = Counter()
immediate = 0
for h,g in enumerate(G):
    if ((Y>=np.minimum(g,S//2)).all(1)).sum()>=4:
        immediate+=1
        continue
    active = fresh()
    need = np.maximum(0,g-S//2)
    for t in atoms(need):
        sol.add_clause([-active,t])
    def block(bounds):
        sol.add_clause([-active]+[-t for t in atoms(bounds)])
    block(g-low)
    for ids in combinations(range(6),4):
        block(g-Y[list(ids)].min(0))
    iterations = 0
    while sol.solve(assumptions=[active]):
        model = {v for v in sol.get_model() if v>0}
        pos = [i for i in range(N) for shift in (0,N) if i+1+shift in model]
        total = G[pos].sum(0) if pos else np.zeros_like(g)
        assert np.all(total>=need) and not np.all(total>=g-low)
        assert (Y+total>=g).all(1).sum()<=3
        minimal = []
        for i in pos:
            if np.all(total-G[i]>=need):
                total-=G[i]
            else:
                minimal.append(i)
        dl,da = -inn[h],-arr[h]
        for i in minimal:
            dl=dl+inn[i]; da=da+arr[i]
        l,w = l0+dl,Z+2*da
        m,v = w.sum(0)//2,l+w.sum(1)//2
        assert np.all(slack(2*l,w)>=0)
        ts = tableaux(l,m,v,4)
        ell = int(da[1:3,0].sum())
        lowts = [a for a in ts if a[1:3,0].sum()<=ell]
        if lowts:
            keep = lowts[:1]; reason = "low"
        elif len(ts)==4:
            keep = ts; reason = "four"
        elif len(ts)==3 and any(np.array_equal(2*ts[i],ts[(i+1)%3]+ts[(i+2)%3]) for i in range(3)):
            keep = ts; reason = "collinear"
        elif len(ts)==3:
            H2 = len(tableaux(2*l,2*m,2*v,None))
            assert H2>=7
            print("COUNTEREXAMPLE",keys[h],[keys[i] for i in minimal],flush=True)
            print("boundary",l.tolist(),m.tolist(),v.tolist())
            print("base",[a.tolist() for a in ts],"witness",w.tolist(),"L(delta)",ell,"H2",H2)
            raise SystemExit
        else:
            raise AssertionError((keys[h],[keys[i] for i in minimal],len(ts),ell))
        # Learn slack thresholds for the actual tableaux, not the particular
        # generators. Every later repair meeting these thresholds keeps them.
        bounds = g-np.min([slack(l0,a-da) for a in keep],axis=0)
        assert np.all(total>=bounds)
        block(bounds)
        certs[len(minimal),reason]+=1
        iterations+=1
    sol.add_clause([-active])
    rounds[iterations]+=1
print("unconditional four-seed exclusions:",immediate)
print("remaining negative generators by learned clauses before UNSAT:",sorted(rounds.items()))
print("learned tableau certificates by minimal repair size:",sorted(certs.items()))
print("Completed arbitrary positive multiplicities with one negative generator.",flush=True)
```
