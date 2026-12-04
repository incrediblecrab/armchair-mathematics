```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from time import monotonic
from multiprocessing import get_context
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

N = 38
V = range(N)
pairs = list(combinations(V, 2))
E = [[0]*N for _ in V]
for i,(u,v) in enumerate(pairs,1):
    E[u][v] = E[v][u] = i
T = len(pairs)+1
start = monotonic()

def has_ap(B):
    # B is a symmetric array of bit masks in the original linear order.
    # An active edge may be extended inward at its terminal endpoint.
    active = [B[i] & (-2 << i) for i in range(len(B))]
    for length in range(1,5):
        if length % 2:
            seen = 0
            nxt = []
            for i,old in enumerate(active):
                nxt.append(B[i] & (-2 << i) & seen)
                seen |= old
        else:
            nxt = [(B[i] & (-2 << i) & ((1 << (x.bit_length()-1))-1)) if x else 0
                   for i,x in enumerate(active)]
        active = nxt
    return any(active)

# Recompute the two-rank cut/gap data, retaining the actual rank words.
words = {}
sign = {}
for low in combinations(range(10),5):
    L = set(low)
    w = tuple(int(i not in L) for i in range(10))
    cnt = [(w[:i].count(0),w[:i].count(1)) for i in range(11)]
    if any(h<k for h,k in cnt): continue
    for cut in range(11):
        h,k = cnt[cut]
        for gap in range(11):
            p,q = cnt[gap]
            for pre in (0,1):
                if not (gap<=cut if pre else gap>=cut): continue
                cyc = [-2]+list(range(gap))+[-1]+list(range(gap,10))
                c = 1+cut+pre
                seq = cyc[c:]+cyc[:c]
                for early in (0,1):
                    B = [0]*12
                    for i,j in combinations(range(12),2):
                        u,v = sorted((seq[i],seq[j]))
                        blue = (v == -1 if u == -2 else
                                ((v<gap)==bool(early)) if u == -1 else w[u]>=w[v])
                        if blue:
                            B[i] |= 1<<j
                            B[j] |= 1<<i
                    if not has_ap(B):
                        words.setdefault((h,k),set()).add(w)
                        sign.setdefault((h,k,pre,early),set()).add((p,q))

from itertools import combinations_with_replacement
part = [tuple(reversed(t)) for t in combinations_with_replacement(range(6),6)]
rp = list(combinations(range(6),2))
profiles = []
for H in part:
    if any((H[r],H[s]) not in words for r,s in rp): continue
    D = [[set(),set()] for _ in (0,1)]
    for P in part:
        for pre in (0,1):
            if any((p>h if pre else p<h) for p,h in zip(P,H)): continue
            for early in (0,1):
                if all((P[r],P[s]) in sign.get((H[r],H[s],pre,early),())
                       for r,s in rp):
                    D[pre][early].add(sum(P))
    if any(x for row in D for x in row): profiles.append((H,D))

assert all(all(p<=3 for p in D[b][1]) and all(p>=25 for p in D[b][0])
           for H,D in profiles for b in (0,1))

# Blue neighbours close to the start have NO common red neighbour on
# the forward arc; those close to the end have none on the backward arc.
# Generate all star masks in that necessary domain, then test the union
# of ALL forced-blue edges, rather than considering outsiders separately.
def star(a):
    cut = 37-a
    order = [(a+1+i)%N for i in range(37)]
    masks = set()
    for H,D in profiles:
        m = sum(H)
        if not 0 <= cut-m <= 7: continue
        def rec(t,j,mask):
            if t==cut and t-j!=m: return
            if j+37-t<7 or t-j>30: return
            if t==37:
                if j==7: masks.add(mask)
                return
            rec(t+1,j,mask)
            b = int(t<cut)
            if j<7 and (t-j in D[b][0] or t-j in D[b][1]):
                rec(t+1,j+1,mask|(1<<t))
        rec(0,0,0)
    out = []
    for mask in sorted(masks):
        B = [0]*N
        prevred = 0
        for t,x in enumerate(order):
            if mask>>t&1:
                B[a] |= 1<<x
                B[x] |= 1<<a
                near = range(t) if prevred<=3 else range(t+1,37)
                for i in near:
                    if not mask>>i&1:
                        y = order[i]
                        B[x] |= 1<<y
                        B[y] |= 1<<x
            else:
                prevred += 1
        if not has_ap(B):
            out.append(mask)
    return order,out,len(masks)

stars = [star(a) for a in V]
print("full stars before/after simultaneous outsider projection:",
      [(raw,len(ms)) for _,ms,raw in stars],flush=True)

class CNF:
    def __init__(self):
        self.n = T
        self.c = [[T]]
    def var(self):
        self.n += 1
        return self.n
    def add(self,*l):
        if T not in l:
            self.c.append([x for x in l if x != -T])
    def atleast(self,l,k):
        enc = CardEnc.atleast(lits=l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
        self.n = max(self.n,enc.nv)
        self.c.extend(enc.clauses)
    def atmost(self,l,k):
        if k>=len(l): return
        enc = CardEnc.atmost(lits=l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
        self.n = max(self.n,enc.nv)
        self.c.extend(enc.clauses)

def thresholds(f,xs,cap):
    row = [T]+[-T]*cap
    for i,x in enumerate(xs,1):
        new = [T]+[-T]*cap
        for j in range(1,min(cap,i)+1):
            y = new[j] = f.var()
            f.add(-row[j],y)
            f.add(-row[j-1],-x,y)
            f.add(-y,row[j],row[j-1])
            f.add(-y,row[j],x)
        row = new
    return row

def install_star(f,a,full):
    order,ms,_ = stars[a]
    # Reduced BDD, only over sites which are blue in some surviving mask.
    sites = [t for t in range(37) if any(m>>t&1 for m in ms)]
    for t,x in enumerate(order):
        if t not in sites:
            f.add(-full,E[a][x])
        else:
            near = range(t) if t<15 else range(t+1,37)
            assert t<=9 or t>=25
            for u in near:
                y = order[u]
                f.add(-full,E[a][x],-E[a][y],-E[x][y])
    unique = {}
    def node(k,cur):
        if not cur: return -T
        if k==len(sites): return T
        t = sites[k]
        red = node(k+1,[m for m in cur if not m>>t&1])
        blue = node(k+1,[m for m in cur if m>>t&1])
        if red==blue: return red
        key = (k,red,blue)
        if key not in unique:
            z = unique[key] = f.var()
            e = E[a][order[t]]
            f.add(-z,-e,red)
            f.add(-z,e,blue)
        return unique[key]
    f.add(-full,node(0,ms))

def ap_formula(f):
    prev = {(i,j):T for i,j in pairs}
    for size in range(1,5):
        nxt = {}
        for v in V:
            seq = ([(i,v) for i in range(v)] if size%2 else
                   [(v,j) for j in range(37,v,-1)])
            seen = -T
            for i,j in seq:
                nxt[i,j] = seen
                if prev[i,j] != -T:
                    z = f.var()
                    f.add(-seen,z)
                    f.add(-prev[i,j],E[i][j],z)
                    seen = z
        prev = nxt
    for (i,j),z in prev.items(): f.add(-z,E[i][j])

def mc_formula(f):
    P = {(i,j):E[i][j] for i,j in pairs}
    for size in range(3,8):
        Q = {}
        for i in range(N-7):
            for j in range(i+size-1,N-(8-size)):
                z = Q[i,j] = f.var()
                for h in range(i+size-2,j):
                    f.add(-P[i,h],-E[h][j],z)
        P = Q
    for (i,h),z in P.items():
        for j in range(h+1,N): f.add(-z,-E[h][j],-E[i][j])
    for q in combinations(range(10),8):
        v = [x+4*t for t,x in enumerate(q)]
        f.add(*[-E[v[t-1]][v[t]] for t in range(8)])

def add_ranks(f,a):
    order = stars[a][0]
    # g[v,r] means that v is in the red star with rank >= r+1.
    g = {v:[E[a][v]]+[f.var() for _ in range(5)]+[-T] for v in order}
    for v in order:
        for r in range(5): f.add(-g[v][r+1],g[v][r])
    for u,v in combinations(order,2):
        for r in range(6):
            f.add(-E[u][v],-g[u][r],-g[v][0],g[v][r+1])
    for r in range(6):
        group = []
        for v in order:
            z = f.var()
            f.add(-z,g[v][r]); f.add(-z,-g[v][r+1])
            f.add(z,-g[v][r],g[v][r+1])
            group.append(z)
        f.atleast(group,5)
    return g

def build(s):
    f = CNF()
    ap_formula(f); mc_formula(f)
    # Once s distinct earlier pairs consume one excess each, just
    # 18-s units remain. Bound EVERY vertex's degree accordingly.
    left = 18-s
    d8,rest = [],[]
    for v in V:
        cap = min(37,9+left)
        row = thresholds(f,[-E[v][u] for u in V if u!=v],cap)
        f.add(row[7])
        f.add(-row[cap])
        d8.append(row[8])
        rest.extend(row[9:cap])
        install_star(f,v,-row[8])
    a,b = 2*s,2*s+1
    f.add(-d8[a]); f.add(-d8[b])
    for h in range(19):
        u,v = d8[2*h],d8[2*h+1]
        if h<s:
            f.add(u,v)
            z = f.var()
            f.add(-u,-v,z)
            rest.append(z)
        else:
            rest.extend((u,v))
    f.atmost(rest,left)
    A,B = add_ranks(f,a),add_ranks(f,b)
    # If ab is red, join a B-prefix to an A-suffix between b and a,
    # then close with ab. The two paths can be trimmed to six interior
    # vertices. If ab is blue these clauses impose nothing.
    order = [(b+1+i)%N for i in range(N-2)]
    for x in order:
        for r in range(6):
            f.add(-E[a][b],-B[x][r],-A[x][0],A[x][r+1])
    for u,v in combinations(order,2):
        for r in range(6):
            f.add(-E[a][b],-E[u][v],-B[u][r],-A[v][0],A[v][min(6,r+2)])
    return f

def counts(mask):
    R = [[False]*N for _ in V]
    for i,(u,v) in enumerate(pairs):
        R[u][v] = R[v][u] = bool(mask>>i&1)
    m = 0
    for a in V:
        d = [int(x>a and R[a][x]) for x in V]
        for _ in range(6):
            d = [sum(d[y] for y in range(a+1,x) if R[y][x]) for x in V]
        m += sum(d[x] for x in range(a+1,N) if R[a][x])
    p = sum(not(R[a][f] or R[f][b] or R[b][e] or R[e][c] or R[c][d])
            for a,b,c,d,e,f in combinations(V,6))
    return m,p

def worker(s):
    f = build(s)
    print("first-full-pair branch",s+1,"CNF",f.n,len(f.c),flush=True)
    with Solver(name="cadical195",bootstrap_with=f.c) as sol:
        ans = sol.solve()
        if not ans:
            print("solver UNSAT; not yet proof-checked",s+1,sol.accum_stats(),flush=True)
        else:
            ps = set(v for v in sol.get_model() if v>0)
            mask = sum(1<<j for j in range(len(pairs)) if j+1 in ps)
            check = counts(mask)
            print("exact tuple counts",check,"of",comb(N,8),comb(N,6),flush=True)
            assert check==(0,0)
            print("VERIFIED red mask",format(mask,"x"),"red edges",mask.bit_count(),flush=True)

ctx = get_context("fork")
for s in (18,17,16,15,14,0):
    remain = 283-(monotonic()-start)
    if remain < 3: break
    p = ctx.Process(target=worker,args=(s,))
    p.start()
    p.join(min(43,remain))
    if p.is_alive():
        p.terminate(); p.join()
        print("branch",s+1,"UNKNOWN (time limit)",flush=True)
    elif p.exitcode:
        raise RuntimeError(("worker failure",s+1,p.exitcode))
```
