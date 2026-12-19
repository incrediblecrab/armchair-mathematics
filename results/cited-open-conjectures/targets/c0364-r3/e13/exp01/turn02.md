```python
from itertools import product, combinations
from collections import defaultdict
from functools import lru_cache
import time, threading
import numpy as np
from pysat.solvers import Solver
from pysat.card import ITotalizer
from scipy.optimize import milp, Bounds, LinearConstraint

start = time.monotonic()
n = 8
V = [(i,j) for i in range(9) for j in range(9-i)]
ix = {v:k for k,v in enumerate(V)}
I = [ix[i,j] for i,j in V if i*j and i+j<8]
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def neighbors(v):
    return {(v[0]+a,v[1]+b) for a,b in D} & ix.keys()
E, rows = [], []
for v in V:
    for w in sorted(neighbors(v)):
        common = neighbors(v) & neighbors(w)
        if v<w and len(common)==2:
            row = np.zeros(len(V),dtype=np.int64)
            row[[ix[v],ix[w]]] = 1
            row[[ix[u] for u in common]] = -1
            E.append((v,w))
            rows.append(row)
R = np.array(rows)
A = R[:,I]
assert A.shape==(84,21)
ei = {e:i for i,e in enumerate(E)}
top = 0
def var():
    global top
    top += 1
    return top
digits = [[var() for _ in range(3)] for j in I]
T = [var() for _ in E]
charge = [[var() for _ in range(3)] for e in E]
S = Solver(name='g4')
def clause(*c):
    S.add_clause([int(a) for a in c])
for d in digits:
    clause(*d)
    for a,b in combinations(d,2):
        clause(-a,-b)
clause(*[-d[0] for d in digits])

# A tight row annihilates r modulo 3. In the two indicator directions
# 1_{r=1},1_{r=2}, its nonzero normal lies on exactly one of three lines.
# Both indicators must be present: a single color itself lifts to a real
# null vector. Full rank then requires two different lines.
for color in (1,2):
    clause(*[d[color] for d in digits])
for i,row in enumerate(A):
    J = list(np.flatnonzero(row))
    for z in charge[i]:
        clause(-z,T[i])
    for values in product(range(3),repeat=len(J)):
        neg = [-digits[j][v] for j,v in zip(J,values)]
        a = sum(int(row[j]) for j,v in zip(J,values) if v==1)
        b = sum(int(row[j]) for j,v in zip(J,values) if v==2)
        if (a+2*b)%3:
            clause(-T[i],*neg)
        else:
            line = -1 if a==b==0 else 0 if a==b else 1 if a==-2*b else 2
            assert line!=2 or b==-2*a
            for j in range(3):
                if j!=line:
                    clause(-charge[i][j],*neg)
for omitted in range(3):
    clause(*[g[k] for g in charge for k in range(3) if k!=omitted])

# At an interior site the signed differences of opposite edge slacks,
# taken in the three orientations below, are equal. Their possible signs
# must therefore intersect. This is necessary at every feasible hive.
for j in I:
    a,b = V[j]
    ed = [ei[tuple(sorted(((a,b),(a+dx,b+dy))))] for dx,dy in D]
    for bits in product(range(2),repeat=6):  # 1 means zero slack
        signs = {-1,0,1}
        for p,m in [(0,3),(4,1),(2,5)]:
            if bits[p] or bits[m]:
                signs &= {bits[m]-bits[p]}
        if not signs:
            clause(*[-T[e] if z else T[e] for e,z in zip(ed,bits)])

# Rank cuts need no floating point. Every 21-row minor has absolute
# determinant <=2^21 by Hadamard, so full rank is equivalent modulo P.
P = 2147483647
seen = set()
def cut(indices):
    key = tuple(map(int,indices))
    if key in seen:
        return False
    seen.add(key)
    clause(*[T[i] for i in key])
    return True
for k in (1,2,3):
    for js in combinations(range(21),k):
        if k>1 and any(not any(np.any((A[:,j]!=0)&(A[:,l]!=0))
                                    for l in js if l!=j) for j in js):
            continue
        for tail in product((-1,1),repeat=k-1):
            cut(np.flatnonzero(A[:,js] @ np.array((1,)+tail)))

def rank_cuts(idx):
    basis = {}
    for i in idx:
        x = list(map(int,A[i]))
        for j in range(21):
            if not x[j]:
                continue
            if j not in basis:
                v = pow(x[j]%P,-1,P)
                basis[j] = [(y*v)%P for y in x]
                break
            v = x[j]
            x = [(y-v*z)%P for y,z in zip(x,basis[j])]
    if len(basis)==21:
        return 21,0
    added = 0
    for free in set(range(21))-basis.keys():
        w = [0]*21
        w[free] = 1
        for j in sorted(basis,reverse=True):
            w[j] = -sum(basis[j][l]*w[l] for l in range(j+1,21))%P
        added += cut(np.flatnonzero((A @ np.array(w,dtype=np.int64))%P))
    return len(basis),added

card = ITotalizer(lits=[-d[0] for d in digits],ubound=21,top_id=top)
S.append_formula(card.cnf.clauses)
# For structural exclusions it is safe to identify r with -r. Actual hive
# optimization below tests both signs; no equality of base counts is assumed.
for j,d in enumerate(digits):
    clause(-d[2],*[-digits[l][0] for l in range(j)])

paths = [[ix[i,0] for i in range(9)],
         [ix[8-i,i] for i in range(9)],
         [ix[0,i] for i in range(9)]]
eye = np.eye(len(V),dtype=np.int64)
boundary = [np.diff(eye[path],axis=0) for path in paths]
parts = np.vstack([v for B in boundary for v in [*list(B[:-1]-B[1:]),B[-1]]])
obj = eye[ix[0,8]]
def integral_lift(r,tight):
    rr = R@r
    lo = -(rr//3)
    hi = np.full(len(E),np.inf)
    hi[tight] = lo[tight]
    M = np.vstack([R,parts,eye[ix[0,0]]])
    L = np.r_[lo,np.zeros(len(parts)+1)]
    U = np.r_[hi,np.full(len(parts),np.inf),0]
    sol = milp(obj,integrality=np.ones(len(V)),bounds=Bounds(-np.inf,np.inf),
               constraints=LinearConstraint(M,L,U),options={'time_limit':6})
    if sol.x is None:
        return None,sol.message
    Y = np.rint(sol.x).astype(np.int64)
    H = 3*Y+r
    assert Y[ix[0,0]]==0 and min(parts@Y)>=0
    assert min(R@H)>=0 and not np.any((R@H)[tight])
    assert rank_cuts(np.flatnonzero(R@H==0))[0]==21
    return (Y,H),sol.message

def four_hives(lam,mu,nu):
    zero = (0,)*8
    widths = [v-l for l,v in zip(lam,nu)]
    @lru_cache(None)
    def walk(i,used,prev):
        if i==8:
            return [()] if used==mu else []
        width = widths[i]
        offset = lam[i-1]-lam[i] if i else width
        K = i+1
        cap = [min(mu[k]-used[k],used[k-1]-used[k] if k else width)
               for k in range(K)]
        pref = [0]
        col = [offset]
        for k in range(K):
            pref.append(pref[-1]+cap[k])
            col.append(col[-1]+prev[k])
        ans = []
        row = [0]*8
        def fill(k,left):
            if k<0:
                u = tuple(x+y for x,y in zip(used,row))
                for tail in walk(i+1,u,tuple(row)):
                    ans.append((tuple(row),)+tail)
                    if len(ans)==4:
                        break
                return
            if left>col[k] or left>pref[k+1]:
                return
            low = max(0,left-pref[k],left-col[k-1] if k else 0)
            for z in range(low,min(cap[k],left)+1):
                row[k]=z
                fill(k-1,left-z)
                if len(ans)==4:
                    return
        fill(K-1,width)
        return ans
    out=[]
    for tab in walk(0,zero,zero):
        h=np.array([sum(lam[:i+j])+sum(sum(row[:j]) for row in tab[:i+j])
                    for i,j in V],dtype=np.int64)
        assert np.min(R@h)>=0
        assert [tuple(B@h) for B in boundary]==[lam,mu,nu]
        out.append(h)
    assert len({tuple(h) for h in out})==len(out)
    return out

deadline = start+237
print("initial rank cuts",len(seen),flush=True)
def solve_until(assumptions,end):
    sec = end-time.monotonic()
    if sec<=0:
        return None
    clock = threading.Timer(sec,S.interrupt)
    clock.start()
    try:
        return S.solve_limited(assumptions=assumptions,expect_interrupt=True)
    finally:
        clock.cancel()
        clock.join()
        S.clear_interrupt()

closed = 0
models = 0
def search(k,end):
    global models
    while time.monotonic()<end:
        ans = solve_until([-card.rhs[k]] if k<21 else [],end)
        if ans is not True:
            return ans
        models += 1
        pos = set(S.get_model())
        r = np.zeros(len(V),dtype=np.int64)
        r[I] = [next(v for v in range(3) if d[v] in pos) for d in digits]
        t = [i for i,z in enumerate(T) if z in pos]
        for idx in [np.flatnonzero((R@r)%3==0),t]:
            rk,added = rank_cuts(idx)
            if rk<21:
                assert added
                break
        else:
            return r,t
    return None

def exhibit(result):
    r,t = result
    print("full-rank structural pattern",r[I].tolist(),"tight",t,flush=True)
    for sign in [1,-1]:
        rs = sign*r%3
        lifted,status = integral_lift(rs,t)
        if lifted is None:
            print("no verified lift for sign",sign,status,flush=True)
            continue
        Y,H = lifted
        triple = [tuple(map(int,B@Y)) for B in boundary]
        hs = four_hives(*triple)
        print("verified exact-denominator-three vertex; outer size",int(obj@Y),
              "lambda,mu,nu",triple,"H interior numerators",H[I].tolist(),
              "base count",len(hs) if len(hs)<4 else 'at least 4',flush=True)
        print("integral offsets from floor, lexicographic interior",
              [(h-Y)[I].tolist() for h in hs],flush=True)
        if len(hs)==4:
            X = np.array([h-Y for h in hs])
            assert not np.any(X[:,list(set(range(len(V)))-set(I))])
            assert np.all(R@Y >= -np.min(X@R.T,axis=0))
        else:
            print("STRONG-HYPOTHESIS SURVIVOR; no stretching-law conclusion",flush=True)
            return
    return

found = False
for k in range(1,22):
    res = search(k,min(start+145,deadline))
    if res is False:
        closed=k
        print("globally impossible support <=",k,"models",models,"cuts",len(seen),flush=True)
    elif res is None:
        print("support search interrupted at",k,flush=True)
        break
    else:
        exhibit(res)
        found=True
        break
if not found and closed<21:
    res = search(21,deadline)
    if isinstance(res,tuple):
        exhibit(res)
    else:
        print("unbounded-support structural search:",res,flush=True)
print("completed support exclusion",closed,"rank-cut models",models,"distinct rank cuts",len(seen))
```
