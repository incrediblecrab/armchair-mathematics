```python
from itertools import combinations
from collections import Counter
from fractions import Fraction
from random import Random
import numpy as np

def mesh(w, h, mode):
    F = []
    rng = Random(1701 + mode)
    for y in range(h - 1):
        for x in range(w - 1):
            a = y*w+x
            b, c, d = a+1, a+w+1, a+w
            flip = (0, (x+y)%2, x%2, rng.randrange(2))[min(mode, 3)]
            F.extend(((a,b,c),(a,c,d)) if not flip else ((a,b,d),(b,c,d)))
    return F

def annulus(m, mode, hub):
    F = []
    rng = Random(2718 + mode)
    for a in range(m):
        b = (a+1)%m
        c, d = m+b, m+a
        flip = (0, a%2, rng.randrange(2))[mode]
        F.extend(((a,b,c),(a,c,d)) if not flip else ((a,b,d),(b,c,d)))
    if hub:
        F.extend((m+a, m+(a+1)%m, 2*m) for a in range(m))
    else:
        F.extend((m,m+a,m+a+1) for a in range(1,m-1))
    return F

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def setup(F):
    n = 1+max(max(f) for f in F)
    N = [0]*n
    edges = Counter()
    for f in F:
        for a,b in combinations(sorted(f),2):
            N[a] |= 1<<b
            N[b] |= 1<<a
            edges[a,b] += 1
    rim = [(1<<a)|(1<<b) for (a,b),m in edges.items() if m==1]
    assert set(edges.values()) <= {1,2} and n-len(edges)+len(F)==1
    return n,N,rim,[sum(1<<v for v in f) for f in F]

def instances(n,N,rim,faces):
    full = (1<<n)-1
    parts = []
    for k in range(1,5):
        for vs in combinations(range(n),k):
            s = sum(1<<v for v in vs)
            reached = 1<<vs[0]
            while True:
                z = reached
                for v in bits(reached):
                    z |= N[v]&s
                if z==reached:
                    break
                reached=z
            if reached!=s:
                continue
            bd = 0
            for v in vs:
                bd |= N[v]
            parts.append((s, bd & ~s, any(s&e==e for e in rim)))
    out = []
    for a,p,r in parts:
        if not r:
            continue
        for b,q,t in parts:
            if b&(a|p) or (t and b<a) or (p&q).bit_count()<2:
                continue
            u = a|b
            M = tuple(i for i,f in enumerate(faces) if not f&u)
            touched = 0
            for i in M:
                touched |= faces[i]
            if touched == full^u:
                out.append((a,b,p,q,M))
    return out

def touched_rows(n,F,M):
    H = [set() for _ in range(n)]
    for i in M:
        for a,b in combinations(F[i],2):
            H[a].add(b)
            H[b].add(a)
    root = F[M[0]]
    used = set(root)
    rows = np.zeros((1,n), dtype=np.uint8)
    rows[0,list(root)] = (0,1,2)
    todo = {v for v in range(n) if H[v]}-used
    while todo:
        v = max(todo,key=lambda x:(len(H[x]&used),len(H[x]),-x))
        prev = sorted(H[v]&used)
        chunks = []
        for c in range(4):
            chunk = rows[(rows[:,prev]!=c).all(axis=1)]
            if len(chunk):
                chunk[:,v] = c
                chunks.append(chunk)
        if not chunks:
            return rows[:0]
        rows = np.concatenate(chunks)
        used.add(v)
        todo.remove(v)
    return rows

def project(rows,ports):
    # Quotient the entire port union by ONE permutation, after the proper join.
    k = len(rows)
    labels = np.full((k,4),4,dtype=np.uint8)
    nxt = np.zeros(k,dtype=np.uint8)
    code = np.zeros(k,dtype=np.uint64)
    ix = np.arange(k)
    for v in ports:
        c = rows[:,v]
        old = labels[ix,c]
        new = old==4
        val = np.where(new,nxt,old)
        labels[ix,c] = val
        nxt += new
        code = (code<<2) | val
    return rows[np.unique(code,return_index=True)[1]]

pop = np.array([s.bit_count() for s in range(16)],dtype=np.uint8)
def local_spec(s,N):
    vs = list(bits(s))
    ids = np.arange(4**len(vs),dtype=np.uint32)
    spec = []
    for v in vs:
        inner = np.zeros(len(ids),dtype=np.uint8)
        for j,w in enumerate(vs):
            if N[v]>>w&1:
                inner |= (1<<((ids>>(2*j))&3)).astype(np.uint8)
        demand = min(3,N[v].bit_count())
        table = np.packbits(pop[inner[None,:] | np.arange(16)[:,None]] >= demand,
                            axis=1,bitorder="little")
        spec.append((list(bits(N[v]&~s)),table))
    return spec

def local_table(rows,spec):
    # A row's bitset contains precisely its valid internal assignments.
    alive = None
    for ext,table in spec:
        seen = np.zeros(len(rows),dtype=np.uint8)
        for w in ext:
            seen |= np.left_shift(np.uint8(1),rows[:,w])
        contrib = table[seen]
        alive = contrib if alive is None else alive & contrib
    return alive

def expanded(N,F,M):
    adj = [set(bits(s)) for s in N]
    for i in M:
        x = len(adj)
        adj.append(set(F[i]))
        for v in F[i]:
            adj[v].add(x)
    return adj

def independent_sat(adj):
    from pysat.solvers import Solver
    def var(v,c):
        return 4*v+c+1
    with Solver(name='g3') as sol:
        for v,S in enumerate(adj):
            sol.add_clause([var(v,c) for c in range(4)])
            for c,d in combinations(range(4),2):
                sol.add_clause([-var(v,c),-var(v,d)])
            m = min(3,len(S))
            if m:
                for bad in combinations(range(4),m-1):
                    sol.add_clause([var(w,c) for w in S for c in range(4) if c not in bad])
        return sol.solve()

def check_instance(n,N,F,item,cache):
    a,b,p,q,M = item
    rows = project(touched_rows(n,F,M),list(bits(p|q)))
    tabs = []
    for s in (a,b):
        if s not in cache:
            cache[s] = local_spec(s,N)
        tabs.append(local_table(rows,cache[s]))
    x,y = (tab.any(axis=1) for tab in tabs)
    # Counts in order: neither, A alone, B alone, both.
    bins = tuple(map(int,np.bincount(x.astype(int)+2*y.astype(int),minlength=4)))
    adj = expanded(N,F,M)
    if not bins[3]:
        print("EMPTY JOIN",dict(F=F,M=M,A=list(bits(a)),B=list(bits(b)),
                                bins=bins,original_CNF_SAT=independent_sat(adj)),flush=True)
        raise SystemExit
    i = int(np.flatnonzero(x&y)[0])
    colors = list(map(int,rows[i]))
    for s,tab in zip((a,b),tabs):
        z = int(np.flatnonzero(np.unpackbits(tab[i],bitorder='little'))[0])
        for j,v in enumerate(bits(s)):
            colors[v] = (z>>(2*j))&3
    for fi in M:
        corners = {colors[v] for v in F[fi]}
        assert len(corners)==3
        colors.append((set(range(4))-corners).pop())
    assert all(len({colors[w] for w in S})>=min(3,len(S)) for S in adj)
    return bins,''.join(map(str,colors))

corpus = [(('mesh',w,h,j),mesh(w,h,j))
          for w,h in ((4,3),(4,4)) for j in range(4)]
corpus += [(('annulus',m,j,hub),annulus(m,j,hub))
           for m in (5,6,7) for j in range(3) for hub in (False,True)]

total = Counter()
by_family = {}
best = {}
for disk,(name,F) in enumerate(corpus):
    n,N,rim,faces = setup(F)
    items = instances(n,N,rim,faces)
    eligible = len(items)
    # Deterministic pilot cap; favor multiple shared neighbors.
    Random(8675309+disk).shuffle(items)
    items.sort(key=lambda t:-(t[2]&t[3]).bit_count())
    items = items[:160]
    summary = Counter(eligible=eligible,tested=len(items))
    cache = {}
    for item in items:
        a,b,p,q,M = item
        bins,witness = check_instance(n,N,F,item,cache)
        neither,only_a,only_b,joint = bins
        summary['port_rows'] += sum(bins)
        summary['joint_rows'] += joint
        summary['two_sided_loss'] += int(bool(only_a and only_b))
        summary['negative_association'] += int(joint*sum(bins)<(joint+only_a)*(joint+only_b))
        summary['shared_'+str((p&q).bit_count())] += 1
        ranks = {'joint_fraction':Fraction(joint,sum(bins))}
        if only_a and only_b:
            ranks['joint_over_smaller_single'] = Fraction(joint,joint+min(only_a,only_b))
        for key,score in ranks.items():
            if key not in best or score<best[key][0]:
                best[key]=(score,dict(disk=name,F=F,M=M,A=list(bits(a)),B=list(bits(b)),
                                      shared=list(bits(p&q)),bins=bins,witness=witness))
    total.update(summary)
    by_family.setdefault(name[0],Counter()).update(summary)
print('DISKS',len(corpus),'TOTAL',dict(total))
for k,v in by_family.items():
    print(k,dict(v))
for k,(score,record) in best.items():
    print('MIN',k,str(score),record)
```
