```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, deque
from time import monotonic
from math import lcm
from fractions import Fraction
import heapq

# Search all rim sizes simultaneously by exact language inclusion. A letter
# (a,b) gives the two spoke parameters; t between letters is the rim parameter.
# In units of half an even path length, three parameters form an admissible
# triangle precisely when each is <= the sum of the others and their sum <= L.
#
# For the quadrangles p,i,q,j, the admissible intervals for a virtual p-q
# parameter must pairwise intersect: I(a,b)=[|a-b|,min(a+b,L-a-b,L/2)].
# This is just the four-cycle's odd-subset inequalities. Thus choose r equal
# to the greatest lower endpoint, and start the word at a letter attaining r.
# The other induced cycles are the hub triangles and the entire rim. Track
# both parity distances around the rim, capped at L, for the latter.
#
# Single paths need no separate enumeration: process branch pairs one by one.
# If their current shortest even/odd distances are de,do (infinity allowed),
# then de+do >= L. Choose an even x in [2,L-1] with L-do <= x <= de.
# Such x exists by parity; the endpoints are distinct. Add paths x,L-x.
# No short odd cycle is introduced, and every pre-existing single path is
# at least as long as its new same-parity path. Backtracking extends a coloring
# to the longer paths. Previously paired edges can retain their lengths.

start_time = monotonic()
deadline = start_time + 253

def tri(a,b,c,L):
    return abs(a-b) <= c <= min(a+b,L-a-b)

def check_candidate(k,letters,rim):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix, vstack
    m,L = len(letters),2*k+3
    E = ([(0,i+2) for i in range(m)] + [(1,i+2) for i in range(m)] +
         [(i+2,2+(i+1)%m) for i in range(m)])
    s = [a for a,b in letters]+[b for a,b in letters]+list(rim)
    adj = [[] for _ in range(2*(m+2))]
    for (u,v),a in zip(E,s):
        for d in (2*a,L-2*a):
            for j in (0,1):
                x,y = 2*u+j,2*v+(j^(d%2))
                adj[x].append((y,d)); adj[y].append((x,d))
    g = 10**12
    for src in range(0,len(adj),2):
        pq = [(0,src)]
        dist = {src:0}
        while pq:
            d,u = heapq.heappop(pq)
            if d != dist[u]: continue
            if u == src+1:
                g = min(g,d)
                break
            for v,w in adj[u]:
                if d+w < dist.get(v,10**12):
                    dist[v] = d+w
                    heapq.heappush(pq,(d+w,v))
    assert g == L
    bags = [(0,1,2,2+i,3+i) for i in range(1,m-1)]
    eq,ub = [],[]
    def row(j,yes=(),no=(),sign=1):
        a,b = sum(1<<bags[j].index(v) for v in yes),sum(1<<bags[j].index(v) for v in no)
        return {32*j+h:sign for h in range(32) if h&a == a and not h&b}
    for j,T in enumerate(bags):
        eq.append((row(j),2*k+1))
        eq.extend((row(j,[v]),k) for v in T)
        if j:
            shared = sorted(set(T)&set(bags[j-1]))
            for h in range(1<<len(shared)):
                yes = [v for i,v in enumerate(shared) if h>>i&1]
                no = [v for v in shared if v not in yes]
                eq.append((row(j,yes,no)|row(j-1,yes,no,-1),0))
    for (u,v),a in zip(E,s):
        j = next(j for j,T in enumerate(bags) if u in T and v in T)
        ub.extend([(row(j,[u,v]),k+1-a),(row(j,[u,v],sign=-1),a-k)])
    def mat(rows):
        M = lil_matrix((len(rows),32*len(bags)),dtype=int)
        for i,(R,_) in enumerate(rows):
            for j,c in R.items(): M[i,j]=c
        return M.tocsr(), np.array([b for _,b in rows],dtype=int)
    A,b = mat(eq); B,c = mat(ub)
    sol = linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=b,A_ub=B,b_ub=c,method="highs")
    def recover(v):
        f = [Fraction(float(t)).limit_denominator(10**6) for t in v]
        D = lcm(*(t.denominator for t in f))
        return [int(D*t) for t in f],D
    def times(M,z):
        M = M.tocsr()
        return [sum(int(M.data[j])*z[M.indices[j]] for j in range(M.indptr[i],M.indptr[i+1]))
                for i in range(M.shape[0])]
    print("strong-color obstruction k,m,spokes,rim,odd_girth",k,m,letters,rim,g,flush=True)
    if sol.success:
        z,D = recover(sol.x)
        assert min(z)>=0 and times(A,z)==[D*int(y) for y in b]
        assert all(w<=D*int(y) for w,y in zip(times(B,z),c))
        print("fractionally colored; exact palette,vertex mass",(2*k+1)*D,k*D,flush=True)
        return
    M = vstack([B,A,-A]).tocsr()
    d = np.r_[c,b,-b]
    dual = linprog(np.zeros(len(d)),A_ub=-M.T,b_ub=np.zeros(M.shape[1]),
                   A_eq=d.reshape(1,-1),b_eq=[-1],method="highs")
    assert dual.success
    y,D = recover(dual.x)
    assert min(y)>=0 and min(times(M.T,y))>=0 and sum(int(i)*j for i,j in zip(d,y))==-D
    print("EXACT FARKAS: (row,multiplier) for [B;A;-A], rhs dot =", -D,
          [(i,j) for i,j in enumerate(y) if j],flush=True)
    raise SystemExit

def search(k):
    L = 2*k+3
    masks = [sum(1<<i for i in T) for T in combinations(range(2*k+1),k)]
    N = len(masks)
    full = (1<<N)-1
    D = [[k-(a&b).bit_count() for b in masks] for a in masks]
    ts = range(1,k+2)
    nbr = {t:[sum(1<<i for i,d in enumerate(ds) if t-1<=d<=t) for ds in D]
           for t in ts}
    missing = {t:N-nbr[t][0].bit_count() for t in ts}
    @lru_cache(maxsize=60000)
    def expand(t,S):
        if S.bit_count()>missing[t]: return full
        out = 0
        while S and out!=full:
            bit = S&-S
            out |= nbr[t][bit.bit_length()-1]
            S ^= bit
        return out
    labels = [(a,b) for a in ts for b in ts]
    rank = lambda ab:(abs(ab[0]-ab[1]),max(ab))
    roots = sorted(((a,b) for a,b in labels if a>=b),key=rank,reverse=True)
    p = 0
    qidx = [D[p].index(h) for h in range(k+1)]
    allow = {(h,(a,b)):nbr[a][p]&nbr[b][qidx[h]] for h in range(k+1) for a,b in labels}
    reps = []
    for h,q in enumerate(qidx):
        P,Q = masks[p],masks[q]
        cells = (P&Q,P&~Q,Q&~P,((1<<(2*k+1))-1)&~(P|Q))
        seen = set()
        for w,W in enumerate(masks):
            key = tuple((W&c).bit_count() for c in cells)
            if key not in seen:
                seen.add(key)
                reps.append((h,w))
    def pack(vals):
        return sum(x << (N*i) for i,x in enumerate(vals))
    totals = [0,0,0]
    complete = failed = 0
    print("starting k,roots,target sets",k,len(roots),N,flush=True)
    for root in roots:
        if monotonic()>deadline: break
        r = root[0]-root[1]
        alpha = [a for a in labels if rank(a)<=rank(root) and tri(*a,r,L)]
        # For r=0 all spoke pairs are identical: setting q=p loses no coloring.
        slots = [(h,w) for h,w in reps if (r or h==0) and allow[h,root]>>w&1]
        init = pack(1<<w for h,w in slots)
        wants = {t:pack(nbr[t][w] for h,w in slots) for t in ts}
        permit = {a:pack(allow[h,a] for h,w in slots) for a in alpha}
        moves = {(a,t):[b for b in alpha if tri(a[0],b[0],t,L) and tri(a[1],b[1],t,L)]
                 for a in alpha for t in ts}
        @lru_cache(maxsize=12000)
        def advance(t,S):
            out = off = 0
            while S:
                out |= expand(t,S&full)<<off
                off += N
                S >>= N
            return out
        # A packed state records all possible current rim sets separately for
        # every hub distance and every orbit of the fixed first rim set.
        # For the same admissibility state, retain inclusion-minimal states:
        # union-of-neighbours, intersection and the acceptance test are monotone.
        ant = defaultdict(set)
        ant[root,0,0,L].add(init)
        Q = deque([(root,0,0,L,init,())])
        pops = closes = depth = 0
        status = "exhausted"
        while Q:
            if monotonic()>deadline:
                status = "timed out"
                break
            a,j,e,o,S,word = Q.popleft()
            if S not in ant[a,j,e,o]: continue
            pops += 1
            depth = max(depth,len(word))
            for t in ts:
                nxt = moves[a,t]
                if not nxt: continue
                ev,od = 2*t,L-2*t
                ee,oo = min(L,e+ev,o+od),min(L,e+od,o+ev)
                if j==3 and root in nxt and oo==L:
                    closes += 1
                    if not S&wants[t]:
                        check_candidate(k,[root]+[b for _,b in word],[x for x,_ in word]+[t])
                        status = "strong obstruction"
                        break
                Y = advance(t,S)
                jj = min(3,j+1)
                for b in nxt:
                    X = Y & permit[b]
                    box = ant[b,jj,ee,oo]
                    if X in box or any(z&X==z for z in box): continue
                    box.difference_update([z for z in box if z&X==X])
                    box.add(X)
                    Q.append((b,jj,ee,oo,X,word+((t,b),)))
            if status!="exhausted": break
        advance.cache_clear()
        print("root,k,status,expanded,closures,max prefix edges",
              root,k,status,pops,closes,depth,flush=True)
        totals[0]+=pops; totals[1]+=closes; totals[2]=max(totals[2],depth)
        if status=="exhausted": complete+=1
        elif status=="strong obstruction": failed+=1
        else: break
    print("k,exhausted roots,total roots,strong obstructions,work",k,complete,len(roots),
          failed,totals,flush=True)
    expand.cache_clear()

for k in (2,3,4,5):
    if monotonic()>deadline: break
    search(k)
```
