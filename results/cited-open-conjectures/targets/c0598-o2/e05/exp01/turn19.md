```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from time import monotonic
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Does the degree-five branch of the guarded-component search remain
# possible at ANY larger order? Use the exhaustive component types from
# turn 9, but derive the range of orders and the attachment costs anew.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def ext(A,m):
    n = len(A)
    return tuple(a | (((m>>i)&1)<<n) for i,a in enumerate(A))+(m,)

def paths6(A,limit=60):
    out = []
    def walk(p,avail):
        x = p[-1]
        for j in bits(A[x]&avail):
            if len(p)==5:
                if p[0]<j:
                    out.append(p+(j,))
            else:
                walk(p+(j,),avail&~A[x])
            if len(out)>=limit:
                return
    for i in range(len(A)):
        walk((i,),((1<<len(A))-1)^(1<<i))
        if len(out)>=limit:
            break
    return out

@lru_cache(None)
def endpoint(A,m):
    B = ext(A,m)
    def walk(i,av):
        return 1+max((walk(j,av&~B[i]) for j in bits(av&B[i])),default=0)
    return walk(len(A),(1<<len(A))-1)

C = tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
cycle = [m for m in range(1,64) if m.bit_count()<=5 and not paths6(ext(C,m),1)]
assert min(map(int.bit_count,cycle))==2
dihedral = [[sum(1<<((a+s*i)%6) for i in bits(m)) for m in range(64)]
            for s in (-1,1) for a in range(6)]
fam = [(0,), (2,1), (2,5,2), (6,5,3), (14,13,11,7), (30,29,27,23,15)]

# A partial attachment to a connected component has a rooted path of
# order >=3 there. Hence it must spend >=3 incidences on the hexagon.
# For each component find the exact minimum partial incidences needed
# just to distinguish vertices that otherwise fold inside the component.
cost = [0]
ncols = [0]
for A in fam[1:]:
    h = len(A)
    obligations = [(i,j) for i in range(h) for j in range(h) if i!=j
                   and not (A[i]&~(A[j]|1<<j))]
    opts = []
    for z in range(1,(1<<h)-1):
        possible = [m for m in cycle if m.bit_count()+z.bit_count()<=5
                    and endpoint(C,m)+endpoint(A,z)<=6]
        if not possible:
            continue
        assert min(map(int.bit_count,possible))>=3
        t = sum(1<<k for k,(i,j) in enumerate(obligations) if z>>i&1 and not (z>>j&1))
        if t:
            opts.append((t,z.bit_count()))
    full = (1<<len(obligations))-1
    @lru_cache(None)
    def lower(need):
        if not need:
            return 0,0
        b = need&-need
        choices = [(lower(need&~u),w) for u,w in opts if u&b]
        return min(r[0]+w for r,w in choices),min(r[1]+1 for r,w in choices)
    a,b = lower(full)
    cost.append(a)
    ncols.append(b)
print("Types K1,K2,P3,K3,K4,K5: minimum partial incidences / distinct partial columns:",
      list(zip(cost,ncols)),flush=True)

# q shell vertices use >=2q cycle slots out of 18. If H of these
# columns are heavy (>=3 cycle slots), at most 2H partial incidences
# and 3q-H total exterior incidences are available. An isolated
# exterior vertex needs at least two. This yields a FINITE list.
cases = set()
for q in range(1,10):
    for H in range(min(q,18-2*q)+1):
        def gen(types,t,w):
            for singles in range((3*q-H-w)//2+1):
                shape = (0,)*singles+types
                n = 6+q+sum(len(fam[i]) for i in shape)
                if n>=21:
                    cases.add((n,q,shape))
            for j in range(t,len(fam)):
                if ncols[j]<=H and w+cost[j]<=min(2*H,3*q-H):
                    gen(types+(j,),j,w+cost[j])
        gen((),1,0)
cases = sorted(cases)
print("All possible larger orders and exterior-shape counts:",
      dict(sorted(Counter(n for n,_,_ in cases).items())),flush=True)

def parts(A,m):
    while m:
        f = c = m&-m
        while f:
            u = 0
            for i in bits(f):
                u |= A[i]
            f = u&m&~c
            c |= f
        yield c
        m ^= c

def game(A,H,k):
    n = len(A)
    B = np.array([a|1<<i for i,a in enumerate(A)],dtype=np.uint32)
    S = np.full((n,)*k,H,dtype=np.uint32)
    for i in range(k):
        S &= ~B.reshape((1,)*i+(n,)+(1,)*(k-1-i))
    ix = np.array([i for b in B for i in bits(int(b))])
    off = np.cumsum([0]+[int(b).bit_count() for b in B[:-1]])
    # Byte tables avoid expanding a table of order 2**(n/2).
    tabs = []
    for i in range(0,n,8):
        tab = [0]
        for b in B[i:i+8]:
            tab += [t|int(b) for t in tab]
        tabs.append(np.array(tab,dtype=np.uint32))
    while True:
        R = np.zeros_like(S)
        for i,tab in enumerate(tabs):
            R |= tab[(S>>(8*i))&255]
        for axis in range(k):
            R = np.bitwise_and.reduceat(np.take(R,ix,axis=axis),off,axis=axis)
        T = S&R
        if np.array_equal(T,S):
            v = S[tuple(np.array(list(combinations_with_replacement(range(n),k))).T)]
            return sum(int(z).bit_count() for z in v),int(np.count_nonzero(v)),len(v)
        S = T

def run(case,deadline,stats):
    n,q,shape = case
    K = list(C)
    groups = []
    for t in shape:
        h = len(K)
        A = fam[t]
        groups.append((t,tuple(range(h,h+len(A)))))
        K.extend(a<<h for a in A)
    h = len(K)
    X = tuple(range(h,n))
    pool = IDPool()
    tr = pool.id()
    with Solver(name="g4",bootstrap_with=[[tr]]) as s:
        def add(*ls):
            if tr not in ls:
                s.add_clause([l for l in ls if l!=-tr])
        def lex(a,b):
            p = tr
            for x,y in zip(a,b):
                add(-p,-x,y)
                t = pool.id()
                add(-p,-x,-y,t)
                add(-p,x,y,t)
                p = t
        @lru_cache(None)
        def both(a,b):
            if -tr in (a,b) or a==-b:
                return -tr
            if a==tr or a==b:
                return b
            if b==tr:
                return a
            t = pool.id()
            add(-t,a)
            add(-t,b)
            return t
        E = [[-tr]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            a = (tr if K[i]>>j&1 else -tr) if j<h else pool.id()
            E[i][j] = E[j][i] = a
        for row in E:
            ls = [l for l in row if abs(l)!=tr]
            lo,hi = 2-row.count(tr),5-row.count(tr)
            if hi < len(ls):
                s.append_formula(CardEnc.atmost(ls,hi,vpool=pool,encoding=EncType.seqcounter).clauses)
            if lo>0:
                s.append_formula(CardEnc.atleast(ls,lo,vpool=pool,encoding=EncType.seqcounter).clauses)
        cols = tuple(range(5,-1,-1))+tuple(range(h-1,5,-1))
        for x in X:
            allow = [m for m in cycle if x!=X[0] or m==min(p[m] for p in dihedral)]
            high = {i:pool.id() for i in (3,4,5)}
            for m in range(64):
                block = [-E[x][i] if m>>i&1 else E[x][i] for i in range(6)]
                if m not in allow:
                    add(*block)
                else:
                    ell = endpoint(C,m)
                    for i,b in high.items():
                        add(*block,b if ell>=i else -b)
            for t,v in groups:
                for z in range(1,1<<len(v)):
                    threshold = 7-endpoint(fam[t],z)
                    b = high.get(threshold,tr if threshold<3 else -tr)
                    add(-b,*(-E[x][y] if z>>i&1 else E[x][y] for i,y in enumerate(v)))
        for x,y in zip(X,X[1:]):
            lex([E[x][i] for i in cols],[E[y][i] for i in cols])
        for t,v in groups:
            vv = v[::-1] if t!=2 else (v[2],v[0])
            for i,j in zip(vv,vv[1:]):
                lex([E[x][i] for x in X],[E[x][j] for x in X])
            add(*(E[x][i] for x in X for i in v))
        for t in set(shape):
            blocks = [v[::-1] for kind,v in groups[::-1] if kind==t]
            for a,b in zip(blocks,blocks[1:]):
                lex([E[x][i] for x in X for i in a],[E[x][i] for x in X for i in b])
        for i in range(n):
            for j in range(n):
                if i!=j:
                    add(*(both(E[i][r],-E[j][r]) for r in range(n) if r not in (i,j)))
        cuts = set()
        templates = set()
        pairs = tuple(combinations(range(6),2))
        def cut(p):
            ls = frozenset(l for i,j in pairs
                           if abs(l:=E[p[i]][p[j]]*(-1 if j==i+1 else 1))!=tr)
            if ls not in cuts:
                cuts.add(ls)
                add(*ls)
        while monotonic()<deadline:
            s.conf_budget(600)
            ans = s.solve_limited()
            if ans is None:
                continue
            if not ans:
                return "UNSAT"
            model = set(s.get_model())
            A = tuple(sum(1<<j for j,l in enumerate(row) if l in model) for row in E)
            pp = paths6(A)
            if pp:
                stats["path models"] += 1
                for p in pp:
                    xx = [i for i in p if i>=h]
                    if len(xx) in (1,2,3):
                        temp = tuple(i if i<h else -1-xx.index(i) for i in p)
                        if temp not in templates:
                            templates.add(temp)
                            for zz in permutations(X,len(xx)):
                                cut(tuple(i if i>=0 else zz[-i-1] for i in temp))
                    else:
                        cut(p)
                continue
            stats["P6-free model visits"] += 1
            F = (1<<n)-1
            B = [a|1<<i for i,a in enumerate(A)]
            c = next((c for c in combinations(range(n),3) if B[c[0]]|B[c[1]]|B[c[2]]==F),None)
            if c:
                stats["dominating triple cut"] += 1
                add(*(both(both(-E[c[0]][r],-E[c[1]][r]),-E[c[2]][r])
                      for r in range(n) if r not in c))
                continue
            for v in range(n):
                # The earlier complete core tests exclude every component
                # of size <=13, regardless of other components.
                if not any((g:=game(A,H,2))[1]==g[2] for H in parts(A,F&~B[v]) if H.bit_count()>=14):
                    stats["guarded component rejection"] += 1
                    break
            else:
                print("ALL-ROOT SURVIVOR: adjacency masks",A,flush=True)
                cert = game(A,F,3)
                print("Full three-cop fixed point (states, covered, total):",cert,flush=True)
                if cert[1]==cert[2]:
                    return "COUNTEREXAMPLE"
            add(*(-l if l in model else l for i,j in combinations(range(n),2)
                  if abs(l:=E[i][j])!=tr))
        return "budget"

start = monotonic()
stats = Counter()
done = Counter()
pending = []
for k,case in enumerate(cases):
    if monotonic()-start>257:
        pending.extend(cases[k:])
        break
    result = run(case,min(start+258,monotonic()+1.3),stats)
    if result=="UNSAT":
        done[case[0]] += 1
    elif result=="budget":
        pending.append(case)
    else:
        break
# Give any isolated expensive cases the remaining time rather than
# allowing the first such case to consume the entire experiment.
left = []
for i,case in enumerate(pending):
    now = monotonic()
    stop = now+max(0,(start+266-now)/(len(pending)-i))
    if stop-now<0.05:
        left.append(case)
        continue
    result = run(case,stop,stats)
    if result=="UNSAT":
        done[case[0]] += 1
    elif result=="budget":
        left.append(case)
    else:
        break
print("Exhausted larger-order degree-five shapes:",dict(sorted(done.items())))
print("Model visits (includes restarts):",dict(stats))
print("Unfinished:",len(left),"by order:",dict(Counter(n for n,_,_ in left)),"first twenty:",left[:20])
```
