```python
import itertools as it
import time, json, hashlib
from collections import Counter, defaultdict
from functools import lru_cache

import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

start = time.monotonic()
V = range(15)
P, Q, F = 127, 32640, 32767
M = np.arange(32768, dtype=np.int32)
pop = np.array([m.bit_count() for m in M.tolist()], dtype=np.int32)
deletions = [sum(1 << i for i in s) for n in range(3) for s in it.combinations(V, n)]
assert len(deletions) == 121
tern = np.array([sum(3**i for i in V if m >> i & 1) for m in range(32768)],
                dtype=np.int32)

def root(t, c, u, p=None):
    return c[u] + '(' + ''.join(sorted(root(t,c,v,u) for v in t[u] if v != p)) + ')'

def allforests():
    types = defaultdict(list)
    for n in range(1,15):
        seen = set()
        for t in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
            parity = nx.single_source_shortest_path_length(t, next(iter(t)))
            centers = nx.center(t)
            for flip in range(2):
                c = {i:'PQ'[(parity[i]+flip)%2] for i in t}
                p = sum(z == 'P' for z in c.values())
                if p > 7 or n-p > 8:
                    continue
                code = min(root(t,c,i) for i in centers)
                if code in seen:
                    continue
                seen.add(code)
                o = defaultdict(list)
                for i in sorted(t):
                    if c[i] == 'P':
                        o[root(t,c,i)].append(i)
                types[n,p].append((t,c,tuple(o.values())))
    for n in range(1,8):
        for p in range(n+1):
            for comps in it.product(types[n,p],types[15-n,7-p]):
                ip, iq = 0,7
                E, reps = [],[]
                for t,c,orb in comps:
                    ids = {}
                    for i in sorted(t):
                        if c[i] == 'P':
                            ids[i] = ip
                            ip += 1
                        else:
                            ids[i] = iq
                            iq += 1
                    reps.extend((ids[o[0]],len(o)) for o in orb)
                    for u,v in t.edges:
                        if c[u] == 'P':
                            u,v = v,u
                        E.append((ids[u],ids[v]))
                assert (ip,iq,len(E),sum(m for _,m in reps)) == (7,15,13,7)
                yield sorted(E),reps

def intervals(E,I,exc):
    # A two-vertex X can have only one Q, its crossing tail. With
    # heavy degree one this tail would need three ordinary Q neighbors
    # in (X - tail) union S, whereas only the two S positions qualify.
    # Reverse for Y; the indegree-five head also needs |Y| >= 3.
    a = [2 + (len(I[u]) == 1) for u,v in E]
    b = [13 - max(2 + (len(I[v]) == 1), 2 + (v == exc)) for u,v in E]
    while True:
        old = a[:],b[:]
        for w,J in enumerate(I):
            cap = 14 - (4 + (w == exc) - len(J))
            val = [a[j] if w < 7 else 13-b[j] for j in J]
            slack = cap - sum(val)
            if slack < 0:
                return None
            for j,t in zip(J,val):
                if w < 7:
                    b[j] = min(b[j],t+slack)
                else:
                    a[j] = max(a[j],13-t-slack)
        if any(l > h for l,h in zip(a,b)):
            return None
        if old == (a,b):
            return list(zip(a,b))

# No component-size sieve: account for every forest by interval packing.
stats = Counter()
jobs = []
for fid,(E,reps) in enumerate(allforests()):
    stats['forests'] += 1
    stats['all_orbits'] += len(reps)
    I = [[j for j,e in enumerate(E) if w in e] for w in V]
    marks = []
    for exc,mul in reps:
        L = intervals(E,I,exc)
        if L is not None:
            marks.append((exc,mul,L))
    if marks:
        jobs.append((fid,E,I,marks))
        stats['size_pass_orbits'] += len(marks)
        stats['size_pass_positions'] += sum(m for _,m,_ in marks)
assert (stats['forests'], stats['all_orbits'], len(jobs),
        stats['size_pass_orbits'], stats['size_pass_positions']) == (5388,30654,52,160,209)
print("size coverage",dict(stats),"surviving_forests",len(jobs),flush=True)

xs,ys = [],[]
for s in deletions:
    if s.bit_count() == 2:
        x = M[((M&s)==0) & (pop>=2) & (pop<=11)]
        xs.append(x)
        ys.append(F^s^x)
XX,YY = np.concatenate(xs),np.concatenate(ys)
del xs,ys

@lru_cache(120)
def light_bound(deg):
    # For one ordinary block, orient its low-degree vertices as rows
    # (reverse the Q block). W rows cannot use any of the B columns.
    # Every U subset of W needs at least 3|U| - capacity(U,B) lights.
    n = len(deg)
    masks = M[:1<<n]
    t = pop[masks,None]
    ban = masks[None,:]
    gap = np.broadcast_to(3*t,(1<<n,1<<n)).copy()
    impossible = np.zeros(gap.shape,dtype=bool)
    for i,d in enumerate(deg):
        own = ((masks>>i)&1)[:,None]
        banned = (ban>>i)&1
        gap -= (1-banned)*np.minimum(d,t-own)
        impossible |= (banned != 0) & (d > n-1-t)
    gap = np.maximum(gap,0)
    for i in range(n):
        v = gap.reshape(-1,2,1<<i,1<<n)
        np.maximum(v[:,1],v[:,0],out=v[:,1])
    return np.where(impossible,100,gap)

def certified_domains(E,I,exc,L,index):
    dp = light_bound(tuple(4+(w==exc)-len(I[w]) for w in range(7)))
    dq = light_bound(tuple(4-len(I[w]) for w in range(7,15)))
    ans = []
    for j,(u,v) in enumerate(E):
        x,y = XX[index[j]],YY[index[j]]
        l,h = L[j]
        ok = (pop[x]>=l) & (pop[x]<=h)
        ok &= (pop[x]>2) | ((x&Q)==1<<u)
        ok &= (pop[y]>2) | ((y&P)==1<<v)
        ok &= ((y&(1<<exc))==0) | (pop[y]>=4-(v==exc))
        x,y = x[ok],y[ok]
        s = F^x^y
        W,Z = x&P,y>>7
        # A nonempty W needs three external neighbors. Ordinary external
        # neighbors are confined to S∩P. The reversed argument holds for Z.
        pmin = np.maximum(dp[W,y&P],np.where(W!=0,3-pop[s&P],0))
        qmin = np.maximum(dq[Z,x>>7],np.where(Z!=0,3-pop[s>>7],0))
        # A light counted on both sides would cross X->Y, which is forbidden.
        ok = pmin+qmin <= 5
        ans.append((x[ok],y[ok]))
    return ans

def check(A,removed=None):
    rows = [0]*15
    for u,v in A:
        if (u,v) != removed:
            rows[u] |= 1<<v
    bad = set()
    for s in deletions:
        live = F^s
        for i in V:
            if not (live>>i)&1:
                continue
            seen = step = 1<<i
            while step:
                b = step&-step
                step ^= b
                new = rows[b.bit_length()-1] & live & ~seen
                seen |= new
                step |= new
            if seen != live:
                if removed is not None:
                    return seen,s,live^seen
                bad.add((seen,live^seen))
    return bad if removed is None else None

def common_sat(E,I,exc,D):
    pool = IDPool()
    C = []
    def fresh():
        return pool.id()
    def eq(ls,k):
        if not 0 <= k <= len(ls):
            C.append([])
        elif k in (0,len(ls)):
            C.extend([[v if k else -v] for v in ls])
        else:
            C.extend(CardEnc.equals(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    a = {(u,v):fresh() for u in V for v in V if u!=v and not(u>=7 and v<7)}
    for w in V:
        eq([b for (u,v),b in a.items() if u==w],3 if w<7 else 4-len(I[w]))
        eq([b for (u,v),b in a.items() if v==w],4+(w==exc)-len(I[w]) if w<7 else 3)
    eq([b for (u,v),b in a.items() if u<7<=v],5)
    X,Y,S = [],[],[]
    for j,(u,v) in enumerate(E):
        x,s,y = [[fresh() for i in V] for k in range(3)]
        X.append(x); Y.append(y); S.append(s)
        for i in V:
            C.extend([[x[i],s[i],y[i]],[-x[i],-s[i]],[-s[i],-y[i]],[-x[i],-y[i]]])
        C.extend([[x[u]],[y[v]]])
        eq(s,2)
        C.extend([[-x[i],-y[k]] for i,k in E if (i,k)!=(u,v)])
        C.extend([[-b,-x[i],-y[k]] for (i,k),b in a.items()])
    for w,J in enumerate(I):
        side = X if w<7 else Y
        for j,k in it.combinations(J,2):
            C.extend([[-side[j][i],-side[k][i]] for i in V])
    empty = any(len(xx)==0 for xx,yy in D)
    if empty:
        C.append([])
    else:
        # Exact local tables, encoded as reduced ternary decision diagrams.
        # No shared-end packing algorithm or pre-pruning of these tables.
        for j,(xx,yy) in enumerate(D):
            words = (tern[F^xx^yy]+2*tern[yy]).tolist()
            level = dict.fromkeys(words,-1)  # -1 = accepting leaf, 0 = absent
            for i in V:
                group = {}
                for word,child in level.items():
                    p,r = divmod(word,3)
                    if p not in group:
                        group[p] = [0,0,0]
                    group[p][r] = child
                level,cache = {},{}
                for p,children in group.items():
                    key = tuple(children)
                    if key not in cache:
                        if len(set(key)) == 1:
                            b = key[0]
                        else:
                            b = fresh()
                            for state,ch in zip((X[j][i],S[j][i],Y[j][i]),key):
                                if ch != -1:
                                    C.append([-b,-state]+([ch] if ch else []))
                        cache[key] = b
                    level[p] = cache[key]
            assert list(level)==[0] and level[0]>0
            C.append([level[0]])
    models = cuts = 0
    with Solver(name='cadical195',bootstrap_with=C) as sl:
        while True:
            sl.conf_budget(30000)
            sat = sl.solve_limited()
            if sat is not True:
                return ('unknown' if sat is None else 'unsat'),models,cuts,sl.accum_stats()['conflicts']
            models += 1
            pos = set(sl.get_model())
            A = sorted(set(E)|{e for e,b in a.items() if b in pos})
            assert len(A)==53 and all(sum(v==i for u,v in A)==(4+(i==exc) if i<7 else 3)
                                      and sum(u==i for u,v in A)==(3 if i<7 else 4) for i in V)
            bad = check(A)
            if not bad:
                cert = [check(A,e) for e in A]
                for e,(x,s,y) in zip(A,cert):
                    assert [b for b in A if (x>>b[0]&1) and (y>>b[1]&1)]==[e]
                print("CANDIDATE",json.dumps(dict(arcs=A,cuts_XSY=cert,connectivity_pass=121)),flush=True)
                return 'candidate',models,cuts,sl.accum_stats()['conflicts']
            for x,y in bad:
                assert not any((x>>u&1) and (y>>v&1) for u,v in E)
                sl.add_clause([b for (u,v),b in a.items() if (x>>u&1) and (y>>v&1)])
            cuts += len(bad)

log = []
for fi,(fid,E,I,marks) in enumerate(jobs):
    cross = np.zeros((256,128),dtype=np.int32)
    for j,(u,v) in enumerate(E):
        cross += (((M[:256,None]>>(u-7))&1)*((M[None,:128]>>v)&1))<<j
    eflags = cross[XX>>7,YY&P]
    idx = [np.flatnonzero(eflags==1<<j) for j in range(13)]
    for exc,mul,L in marks:
        D = certified_domains(E,I,exc,L,idx)
        empty = any(not len(x) for x,y in D)
        status,models,cuts,conflicts = common_sat(E,I,exc,D)
        stats[('empty_table_' if empty else 'joint_')+status] += 1
        stats[status+'_positions'] += mul
        stats['models'] += models
        stats['connectivity_cuts'] += cuts
        stats['conflicts'] += conflicts
        log.append((fid,exc,mul,empty,status))
        if status != 'unsat':
            print("non-UNSAT",log[-1],flush=True)
        if status == 'candidate':
            break
    if (fi+1)%10 == 0:
        print("progress",fi+1,len(log),"elapsed",round(time.monotonic()-start,1),flush=True)
    if stats['candidate_positions'] or time.monotonic()-start>265:
        break
print("results",dict(stats),"processed",len(log),"elapsed",round(time.monotonic()-start,1),
      "log_sha256",hashlib.sha256(json.dumps(log,separators=(',',':')).encode()).hexdigest(),flush=True)
```
