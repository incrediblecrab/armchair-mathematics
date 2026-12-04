```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Cadical195

start = monotonic()
deadline = start + 268
N, K = 40, 20
E = list(combinations(range(N), 2))
V = [[0]*N for _ in range(N)]
for v,(a,b) in enumerate(E,1):
    V[a][b] = V[b][a] = v

L = (0,6,0,6,0,6,0,0)
U = (7,7,1,7,1,7,1,7)
def blue(a,b):
    i,x = divmod(a,8)
    j,y = divmod(b,8)
    if i == j: return False
    if (i,j) == (0,1): return L[x] <= y
    if (i,j) in ((1,2),(2,3)): return x < y
    if (i,j) == (3,4): return x <= U[y]
    if (i,j) == (0,4): return L[x]+2 > U[y]
    return True

seed = [False]+[blue(a,b) for a,b in E]
red = [v for v in range(1,781) if not seed[v]]
oldblue = [v for v in range(1,781) if seed[v]]
def mir(v):
    a,b = E[v-1]
    return V[39-b][39-a]
assert len(oldblue)==507 and all(seed[v]==seed[mir(v)] for v in red+oldblue)

Q = (0,2,4,6,7,32,33,35,37,39)
o = (0,9,1,8,2,7,3,6,4,5)
ps = [[V[q[i]][q[j]] for i,j in zip(o,o[1:])] for q in (Q,Q[::-1])]
branches = sorted(ps[0],key=lambda v:(sum(E[v-1])!=39,v))
s = Cadical195()
top = 780
def fresh():
    global top
    top += 1
    return top

two = {}
for a in range(N):
    for d in range(2,N-1):
        b = (a+d)%N
        z = two[a,b] = fresh()
        for u in range(1,d):
            c = (a+u)%N
            s.add_clause([-V[a][c],-V[c][b],z])
for a in range(N):
    for d in range(4,N):
        b = (a+d)%N
        for u in range(2,d-1):
            c = (a+u)%N
            s.add_clause([-V[a][b],-two[a,c],-two[c,b]])
s.append_formula(ps)

@cache
def state(out,high,l,h,t):
    anchor = h if high else l
    if not 0<=anchor<N: return 0
    if not out and not (0<=l<=h<N and h-l+1>=t): return 0
    if t==1: return None
    if not 0<=l<h<N: return 0
    dl,dh = (-1,1) if out else (1,-1)
    if high:
        skip = state(out,True,l+dl,h,t)
        tail = state(out,False,l,h+dh,t-1)
    else:
        skip = state(out,False,l,h+dh,t)
        tail = state(out,True,l+dl,h,t-1)
    if tail==0: return skip
    e = V[l][h]
    if skip==0 and tail is None: return -e
    z = fresh()
    if skip: s.add_clause([-skip,z])
    s.add_clause([e,z] if tail is None else [e,-tail,z])
    return z

for l,h in E:
    for t in (1,5,9):
        for a,b in ((state(True,False,l,h+1,t),state(False,True,l+1,h,10-t)),
                    (state(True,True,l-1,h,t),state(False,False,l,h-1,10-t))):
            if a!=0 and b!=0:
                s.add_clause([V[l][h]]+[-z for z in (a,b) if z is not None])

def ct(xs,k):
    global top
    if len(xs)<=1: return list(xs)
    c = ITotalizer(lits=list(xs),ubound=k,top_id=top)
    s.append_formula(c.cnf.clauses)
    top = c.top_id
    return list(c.rhs)

def merge(a,b,k,exact=False):
    if not a: return b
    if not b: return a
    r = [fresh() for _ in range(min(k+1,len(a)+len(b)))]
    for i,x in enumerate(a): s.add_clause([-x,r[i]])
    for i,x in enumerate(b): s.add_clause([-x,r[i]])
    for i,x in enumerate(a):
        for j,y in enumerate(b[:k-i]): s.add_clause([-x,-y,r[i+j+1]])
    if exact:
        for i in range(min(k,len(a))+1):
            for j in range(min(k-i,len(b))+1):
                if i+j<len(r): s.add_clause([-r[i+j]]+a[i:i+1]+b[j:j+1])
    return r

@cache
def exc(xs):
    if len(xs)<=1: return list(xs)
    m = len(xs)//2
    return merge(exc(xs[:m]),exc(xs[m:]),K,True)

left = tuple(v for v in red if sum(E[v-1])<39)
right = tuple(mir(v) for v in left)
axis = tuple(v for v in red if mir(v)==v)
ha,hb,ax = map(exc,(left,right,axis))
total = merge(merge(ha,hb,K,True),ax,K,True)
dr = ct([-v for v in oldblue],K+11)

# Peel INNERMOST edges of the induced red graph, alternating the grouping
# endpoint. Before round t (zero based), each surviving edge has span
# >=t+1 and begins an inward order-(t+2) path at its grouping endpoint.
# Indeed, a survivor can follow the edge removed at the same endpoint in
# the preceding round, whose other endpoint was strictly nearer.
#
# An outward prefix of order 9-t ending at that endpoint, with its last
# other endpoint outside the interval on the appropriate side, makes this
# slot unusable: concatenation would have (9-t)+(t+2)-1 = 10 vertices.
# With no P10, eight rounds exhaust all edges. Hence the number of these
# certified empty slots plus actual red edges cannot exceed 8*m-36.
extra_roots = []
half_roots = {-1:[],1:[]}
intervals = [(8,31),(8,19),(20,31),(8,23),(16,31),(12,27),
             (8,17),(22,31),(10,21),(18,29)]
for lo,hi in intervals:
    a = tuple(v for v in red if lo<=E[v-1][0]<E[v-1][1]<=hi)
    ds = [-v for v in oldblue if lo<=E[v-1][0]<E[v-1][1]<=hi]
    assert len(a)==8*(hi-lo+1)-36
    ar,dd = exc(a),ct(ds,K)
    aset = set(a)
    for first_high in (False,True):
        missed = []
        for t in range(8):
            high = bool(first_high) ^ bool(t%2)
            if high:
                ms = [state(True,True,lo-1,h,9-t) for h in range(lo+t+1,hi+1)]
            else:
                ms = [state(True,False,l,hi+1,9-t) for l in range(lo,hi-t)]
            for z in ms:
                if z:
                    w = fresh()
                    s.add_clause([-z,w])
                    missed.append(w)
        penal = merge(dd,ct(missed,K),K)
        for u,v in zip(penal,ar): s.add_clause([-u,v])
        if (lo,hi)==(8,31):
            extra_roots.append(merge(penal,exc(tuple(v for v in red if v not in aset)),K))
        if (lo,hi) in ((8,19),(20,31)):
            vs,sgn = (left,-1) if hi<20 else (right,1)
            assert aset<=set(vs)
            half_roots[sgn].append(merge(penal,exc(tuple(v for v in vs if v not in aset)),K))

def pathcuts(B):
    lo,hi = ([[None]*N for _ in range(N)] for _ in range(2))
    ans = set()
    for i in range(N): lo[i][i] = hi[i][i] = (i,)
    for d in range(1,N):
        for l in range(N-d):
            h = l+d
            p,q = lo[l][h-1],hi[l+1][h]
            if not B[V[l][h]]:
                a,b = (l,)+q,(h,)+p
                for c in (a,b):
                    if len(c)>=10:
                        ans.add(tuple(sorted(V[i][j] for i,j in zip(c[:9],c[1:10]))))
                if len(a)>len(p): p=a
                if len(b)>len(q): q=b
            lo[l][h],hi[l][h] = p,q
    return ans

def certificate(B):
    @cache
    def cnt(l,h,t,hi):
        if h-l+1<t: return 0
        if t==1: return 1
        if hi:
            return sum(cnt(j,h-1,t-1,False) for j in range(l,h-t+2)
                       if not B[V[j][h]])
        return sum(cnt(l+1,j,t-1,True) for j in range(l+t-1,h+1)
                   if not B[V[l][j]])
    return (sum(cnt(i,39,10,False) for i in range(N)),
            sum(cnt(0,i,10,True) for i in range(N)),
            sum(B[V[a][b]] and B[V[b][c]] and B[V[c][d]]
                and B[V[d][e]] and B[V[a][e]]
                for a,b,c,d,e in combinations(range(N),5)))

assert certificate(seed)==(1,1,0)
cuts = set()
for v in oldblue:
    B = seed.copy()
    B[v] = False
    cuts.update(pathcuts(B))
s.append_formula(sorted(cuts))
s.set_phases(oldblue+[-v for v in red])
print("exterior-prefix cuts on",len(intervals),"tight intervals; setup seconds",
      round(monotonic()-start,2),flush=True)

def run():
    last = 16
    for k in range(17,K+1):
        for j in range(3 if k==17 else 0,9):
            e = branches[j]
            ass = [-total[k],total[k-1],-dr[k+11],e]+[-w for w in branches[:j]]
            ass += [-r[k] for r in extra_roots]
            fixed = all(v==mir(v) for v in branches[:j+1])
            first = 6 if (k,j)==(17,3) else 0
            for h in (range(first,(k-1)//2+1) if fixed else [None]):
                q = ass.copy()
                if h is not None:
                    q += [-ha[h],-hb[k-1-h]]
                    if h: q += [ha[h-1],hb[h-1]]
                    q += [-r[h] for r in half_roots[-1]]
                    q += [-r[k-1-h] for r in half_roots[1]]
                    if k-2*h<len(ax): q.append(-ax[k-2*h])
                ts = monotonic()
                ans = None
                while monotonic()<deadline:
                    s.conf_budget(1400)
                    ans = s.solve_limited(assumptions=q)
                    if ans is None: continue
                    if ans is False: break
                    pos = {w for w in s.get_model() if 1<=w<=780}
                    B = [v in pos for v in range(781)]
                    bad = pathcuts(B)
                    if bad:
                        s.append_formula(sorted(bad))
                        ans = None
                        continue
                    cert = certificate(B)
                    A = [E[v-1] for v in red if B[v]]
                    D = [E[v-1] for v in oldblue if not B[v]]
                    assert cert==(0,0,0) and len(A)==k and len(D)<=k+11
                    print("WITNESS cap",k,"A",A,"D",D,"(I,R,C)",cert,flush=True)
                    return
                print({False:"UNSAT",None:"UNRESOLVED"}[ans],"cap",k,"branch",j,E[e-1],
                      "half-cost",h,"seconds",round(monotonic()-ts,2),flush=True)
                if ans is None:
                    print("largest global UNSAT cap",last,flush=True)
                    return
            print("branch UNSAT",k,j,flush=True)
        last = k
        print("GLOBAL UNSAT cap",last,flush=True)
run()
```
