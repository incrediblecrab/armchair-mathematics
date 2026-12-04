```python
from itertools import combinations
from functools import cache
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Cadical195

start = monotonic()
end = start + 268
K = 20
E = list(combinations(range(40),2))
V = [[0]*40 for _ in range(40)]
for v,(a,b) in enumerate(E,1):
    V[a][b] = V[b][a] = v

L = (0,6,0,6,0,6,0,0)
U = (7,7,1,7,1,7,1,7)
def blue(a,b):
    p,x = divmod(a,8)
    q,y = divmod(b,8)
    if p == q: return False
    if (p,q)==(0,1): return L[x]<=y
    if (p,q) in ((1,2),(2,3)): return x<y
    if (p,q)==(3,4): return x<=U[y]
    if (p,q)==(0,4): return L[x]+2>U[y]
    return True

seed = [False]+[blue(a,b) for a,b in E]
red = [v for v in range(1,781) if not seed[v]]
oldblue = [v for v in range(1,781) if seed[v]]
def mir(v):
    a,b = E[v-1]
    return V[39-b][39-a]
Q = (0,2,4,6,7,32,33,35,37,39)
o = (0,9,1,8,2,7,3,6,4,5)
ps = [[V[q[i]][q[j]] for i,j in zip(o,o[1:])] for q in (Q,Q[::-1])]
branches = sorted(ps[0],key=lambda v:(sum(E[v-1])!=39,v))
assert set(map(mir,branches))==set(ps[1])
assert all(seed[v]==seed[mir(v)] for v in red+oldblue)

s = Cadical195()
top = 780
def fresh():
    global top
    top += 1
    return top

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
        for i in range(min(len(a),k)+1):
            for j in range(min(len(b),k-i)+1):
                if i+j<len(r): s.add_clause([-r[i+j]]+a[i:i+1]+b[j:j+1])
    return r

@cache
def exact(xs):
    if len(xs)<=1: return list(xs)
    m = len(xs)//2
    return merge(exact(xs[:m]),exact(xs[m:]),K,True)

two = {}
for a in range(40):
    for d in range(2,39):
        b = (a+d)%40
        z = two[a,b] = fresh()
        for u in range(1,d):
            c = (a+u)%40
            s.add_clause([-V[a][c],-V[c][b],z])
for a in range(40):
    for d in range(4,40):
        b = (a+d)%40
        for u in range(2,d-1):
            c = (a+u)%40
            s.add_clause([-V[a][b],-two[a,c],-two[c,b]])
s.append_formula(ps)

@cache
def path(out,hi,l,h,t):
    if not 0<=(h if hi else l)<40: return 0
    if not out and not (0<=l<=h<40 and h-l+1>=t): return 0
    if t==1: return None
    if not 0<=l<h<40: return 0
    dl,dh = (-1,1) if out else (1,-1)
    if hi:
        skip,tail = path(out,hi,l+dl,h,t),path(out,False,l,h+dh,t-1)
    else:
        skip,tail = path(out,hi,l,h+dh,t),path(out,True,l+dl,h,t-1)
    if tail==0: return skip
    e = V[l][h]
    if skip==0 and tail is None: return -e
    z = fresh()
    if skip: s.add_clause([-skip,z])
    s.add_clause([e,z] if tail is None else [e,-tail,z])
    return z

for l,h in E:
    for t in (1,5,9):
        for a,b in ((path(True,False,l,h+1,t),path(False,True,l+1,h,10-t)),
                    (path(True,True,l-1,h,t),path(False,False,l,h-1,10-t))):
            if a!=0 and b!=0:
                s.add_clause([V[l][h]]+[-z for z in (a,b) if z is not None])

# For each required outer blue edge, its common neighbors in the middle
# have no forward blue 3-vertex path. Explicitly partition them into
# two red cliques. Any common neighbor on the opposite arc limits their
# union to a single red clique, even without using the outer edge.
for e in set(ps[0]+ps[1]):
    x,y = E[e-1]
    classes = [[],[]]
    common = []
    for b in range(8,32):
        p,q = V[x][b],V[b][y]
        c = fresh()
        common.append(c)
        s.add_clause([-p,-q,c])
        s.add_clause([-c,p]); s.add_clause([-c,q])
        a,d = fresh(),fresh()
        s.add_clause([-e,-c,a,d])
        s.add_clause([-a,-d])
        for z in (a,d):
            s.add_clause([-z,e]); s.add_clause([-z,c])
        s.add_clause([-a,-two[x,b]]) if (x,b) in two else None
        s.add_clause([-d,-two[b,y]]) if (b,y) in two else None
        classes[0].append(a); classes[1].append(d)
    for cls in classes:
        s.add_clause([-ct(cls,9)[9]])
        for i,j in combinations(range(24),2):
            s.add_clause([-cls[i],-cls[j],-V[8+i][8+j]])
    co = ct(common,18)
    s.add_clause([-e,-co[18]])
    for z in list(range(x))+list(range(y+1,40)):
        s.add_clause([-V[x][z],-V[y][z],-co[9]])

left = tuple(v for v in red if sum(E[v-1])<39)
right = tuple(map(mir,left))
axis = tuple(v for v in red if v==mir(v))
ha,hb,ax = map(exact,(left,right,axis))
total = merge(merge(ha,hb,K,True),ax,K,True)
dr = ct([-v for v in oldblue],K+11)

def inrange(v,l,h):
    a,b = E[v-1]
    return l<=a<b<h
mid = tuple(v for v in red if inrange(v,8,32))
assert len(mid)==156
outer = exact(tuple(v for v in red if v not in set(mid)))
extra = []
for l,h in [(8,32)]+[(8,h) for h in range(17,32)]+[(l,32) for l in range(9,24)]:
    ar = exact(tuple(v for v in mid if inrange(v,l,h)))
    ds = [-v for v in oldblue if inrange(v,l,h)]
    dd = ct(ds,K)
    for d,a in zip(dd,ar): s.add_clause([-d,a])
    if (l,h)==(8,32): extra.append(merge(outer,dd,K))

# Separate left and right leg-deletion budgets. Both are simultaneously
# charged, even if the two outer additions block opposite sides at b.
rows = []
for b in range(16,24):
    sides = []
    for rev in (False,True):
        ixs = [i for i in (range(24,32) if rev else range(8,16)) if seed[V[i][b]]]
        r = ct([-V[i][b] for i in ixs],K)
        for x in Q[:5]:
            a = 39-x if rev else x
            z = two[b,a] if rev else two[a,b]
            for w,u in zip(ct([V[a][i] for i in ixs],K),r):
                s.add_clause([z,-w,u])
        sides.append(r)
    rows.append(merge(*sides,K))
r = []
for row in rows: r = merge(r,row,K)
extra.append(merge(outer,r,K))

def pathcuts(B):
    lo,hi = ([[None]*40 for _ in range(40)] for _ in range(2))
    ans = set()
    for i in range(40): lo[i][i] = hi[i][i] = (i,)
    for d in range(1,40):
        for l in range(40-d):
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
    return (sum(cnt(i,39,10,False) for i in range(40)),
            sum(cnt(0,i,10,True) for i in range(40)),
            sum(B[V[a][b]] and B[V[b][c]] and B[V[c][d]]
                and B[V[d][e]] and B[V[a][e]]
                for a,b,c,d,e in combinations(range(40),5)))

assert len(oldblue)==507 and certificate(seed)==(1,1,0)
cuts = set()
for v in oldblue:
    B = seed.copy()
    B[v] = False
    cuts.update(pathcuts(B))
s.append_formula(sorted(cuts))
s.set_phases(oldblue+[-v for v in red])

def jobs(k):
    if k>17:
        for i in range(5):
            for h in range((k-1)//2+1):
                a = [branches[i]]+[-v for v in branches[:i]]
                a += [-ha[h],-hb[k-1-h]]
                if h: a += [ha[h-1],hb[h-1]]
                yield ("axis",i,h),a
    # Without a common seed-path edge, let i and j be the first added
    # non-axis edges on the two paths. Reflection swaps i,j. Impose
    # i<=j, not equality, retaining every possible repair up to reflection.
    for i in range(5,9):
        for j in range(i,9):
            a = [branches[i],mir(branches[j])]
            a += [-v for v in branches[:i]]+[-mir(v) for v in branches[:j]]
            yield ("nonaxis",i,j),a

def run():
    last = 16
    for k in range(17,K+1):
        cap = [-total[k],total[k-1],-dr[k+11]]+[-r[k] for r in extra]
        for label,a in jobs(k):
            ts = monotonic()
            while monotonic()<end:
                s.conf_budget(1400)
                ans = s.solve_limited(assumptions=cap+a)
                if ans is None: continue
                if ans is False:
                    print("UNSAT",k,label,"seconds",round(monotonic()-ts,2),flush=True)
                    break
                pos = {w for w in s.get_model() if 1<=w<=780}
                B = [v in pos for v in range(781)]
                bad = pathcuts(B)
                if bad:
                    s.append_formula(sorted(bad))
                    continue
                cert = certificate(B)
                A = [E[v-1] for v in red if B[v]]
                D = [E[v-1] for v in oldblue if not B[v]]
                assert cert==(0,0,0) and len(A)==k and len(D)<=k+11
                print("WITNESS cap",k,"A",A,"D",D,"(I,R,C)",cert,flush=True)
                return
            else:
                print("UNRESOLVED",k,label,"largest global UNSAT cap",last,flush=True)
                return
        last = k
        print("GLOBAL UNSAT cap",k,flush=True)
print("branch order",[E[v-1] for v in branches],"setup seconds",
      round(monotonic()-start,2),flush=True)
run()
```
