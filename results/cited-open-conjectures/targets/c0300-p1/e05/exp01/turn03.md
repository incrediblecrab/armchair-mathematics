```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import lcm
from time import monotonic
import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = monotonic()
N, first, stop = 22, 0, None

def rooted(T,v,u,sign):
    ids = {v:0}
    queue = [(v,u)]
    code = bytearray()
    for w,parent in queue:
        row = T[w]
        j,d = row.index(parent),len(row)
        code.append(d)
        for k in range(d):
            y = row[(j+sign*k)%d]
            if y not in ids:
                ids[y] = len(ids)
                queue.append((y,w))
            code.append(ids[y])
    return bytes(code)

def canonical(T):
    colors = [(len(row),tuple(sorted(len(T[u]) for u in row))) for row in T]
    counts = Counter(colors)
    c = min(counts,key=lambda k:(counts[k],k))
    flags = [(v,u) for v,row in enumerate(T) if colors[v]==c for u in row]
    counts = Counter(colors[u] for v,u in flags)
    b = min(counts,key=lambda k:(counts[k],k))
    return min(rooted(T,v,u,s) for v,u in flags if colors[u]==b for s in (-1,1))

def census(n):
    target = n//2+2
    level = [((1,2,3),(2,0,3),(0,1,3),(1,0,2))]
    for m in range(4,target):
        seen = {}
        for T in level:
            for d in (3,4,5):
                if (d==3 and m+1==target) or min(map(len,T)) < d-1:
                    continue
                need = {v for v,r in enumerate(T) if len(r)<d}
                if len(need)>2:
                    continue
                for w,row in enumerate(T):
                    if len(row)<2*d-4:
                        continue
                    for i in range(len(row)):
                        r = row[i:]+row[:i]
                        p,q = r[0],r[d-2]
                        if need-{p,q} or (d==3 and w!=min(w,p,q)):
                            continue
                        S = list(T)
                        S[w] = (p,m)+r[d-2:]
                        j = T[p].index(w)
                        S[p] = T[p][:j]+(m,)+T[p][j:]
                        j = T[q].index(w)+1
                        S[q] = T[q][:j]+(m,)+T[q][j:]
                        for u in r[1:d-2]:
                            j = T[u].index(w)
                            S[u] = T[u][:j]+(m,)+T[u][j+1:]
                        S.append((w,)+r[:d-1])
                        if sum(len(z)==3 for z in S)<=2*(target-m-1):
                            S = tuple(S)
                            seen.setdefault(canonical(S),S)
        level = list(seen.values())
    return level

def dual(T):
    faces = sorted((v,u,row[(j+1)%len(row)]) for v,row in enumerate(T)
                   for j,u in enumerate(row) if v<min(u,row[(j+1)%len(row)]))
    edges = [[tuple(sorted((f[j],f[(j+1)%3]))) for j in range(3)] for f in faces]
    sides = {}
    for i,ee in enumerate(edges):
        for e in ee:
            sides.setdefault(e,[]).append(i)
    assert all(len(s)==2 for s in sides.values())
    return tuple(tuple(sides[e][0]^sides[e][1]^i for e in ee) for i,ee in enumerate(edges))

def marks(R):
    reps = {}
    for x,row in enumerate(R):
        for a in row:
            b,c = sorted(set(row)-{a})
            if not ((set(R[a]) & (set(R[b])|set(R[c])))-{x}):
                continue
            key = min(rooted(R,x,a,1),rooted(R,x,a,-1))
            if key not in reps:
                reps[key] = [x,a,0]
            reps[key][2] += 1
    return list(reps.values())

def prepare(R,x):
    n = len(R)
    T = sorted(R[x])
    interior = sorted(set(range(n))-{x,*T})
    adj = [sum(1<<u for u in row) for row in R]
    base = sum(1<<v for v in interior)
    comp = [base & ~(z | (1<<v)) for v,z in enumerate(adj)]
    cols = []

    def maximal(s,p,e):
        if not p:
            if not e:
                cols.append(s)
            return
        pivot = ((p|e)&-(p|e)).bit_length()-1
        choices = p & ~comp[pivot]
        while choices:
            bit = choices & -choices
            choices ^= bit
            k = bit.bit_length()-1
            maximal(s|bit,p&comp[k],e&comp[k])
            p ^= bit
            e |= bit

    for mask in range(8):
        s,p = 0,base
        for j,v in enumerate(T):
            if mask>>j&1:
                s |= 1<<v
                p &= ~adj[v]
        maximal(s,p,0)
    bits = np.array(cols,dtype=np.int64)
    B = ((bits[None,:]>>np.arange(n)[:,None])&1).astype(np.int8)
    E = np.zeros((4,len(cols)+1),dtype=np.int8)
    E[0,:-1],E[1:,:-1] = 1,B[T]
    U = np.zeros((len(interior)+3,len(cols)+1),dtype=np.int8)
    U[:-3,:-1],U[-3:,-1] = -B[interior],1
    obj = np.zeros(len(cols)+1)
    obj[-1] = -1
    return T,interior,adj,cols,B,E,U,obj

def certify(R,x,a,data):
    T,interior,adj,cols,B,E,U,obj = data
    b,c = sorted(set(T)-{a})
    ab,ac = (1<<a)|(1<<b),(1<<a)|(1<<c)
    U[-3,:-1],U[-2,:-1],U[-1,:-1] = B[a]&B[b],B[a]&B[c],B[a]&B[b]&B[c]
    res = linprog(obj,A_eq=E,b_eq=[8,3,3,3],A_ub=U,
                  b_ub=[-3]*len(interior)+[2,2,1],method="highs-ds")
    if not res.success:
        return None,res.message
    pos = np.flatnonzero(res.x[:-1]>1e-10)
    for bound in (10000,10**6,10**8):
        z = [F(float(res.x[j])).limit_denominator(bound) for j in pos]
        D = lcm(*(p.denominator for p in z))
        atoms = {cols[j]:p.numerator*(D//p.denominator) for j,p in zip(pos,z) if p}
        def mass(k):
            return sum(m for s,m in atoms.items() if s&k==k)
        if mass(0)!=8*D or any(m<=0 for m in atoms.values()):
            continue
        if any(mass(1<<v)!=3*D for v in T) or any(mass(1<<v)<3*D for v in interior):
            continue
        h = tuple(F(mass(k),D) for k in (ab,ac,ab|ac))
        slack = min(2-h[0],2-h[1],1-h[2])
        if slack<0:
            continue
        for v in interior:
            bit = 1<<v
            excess = mass(bit)-3*D
            if excess:
                for s in list(atoms):
                    if s&bit:
                        m = min(excess,atoms[s])
                        atoms[s] -= m
                        if not atoms[s]:
                            del atoms[s]
                        atoms[s^bit] = atoms.get(s^bit,0)+m
                        excess -= m
                        if not excess:
                            break
            assert not excess
        assert mass(0)==8*D and all(m>0 for m in atoms.values())
        assert all(mass(1<<v)==(0 if v==x else 3*D) for v in range(len(R)))
        assert all(not (s&adj[v]) for s in atoms for v in range(len(R)) if s>>v&1)
        assert tuple(F(mass(k),D) for k in (ab,ac,ab|ac))==h
        return (slack,D,atoms,h),None
    return None,"unreconstructed"

def full_witness(R,x,a):
    n = len(R)
    b,c = sorted(set(R[x])-{a})
    G = nx.Graph((v,u) for v,row in enumerate(R) for u in row)
    G.remove_node(x)
    nx.add_cycle(G,range(n,n+5))
    G.add_edges_from(((b,n),(a,n+1),(c,n+2)))
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    assert max(dict(G.degree()).values())==3 and not list(nx.selfloop_edges(G))
    vs = sorted(G)
    ix = {v:i for i,v in enumerate(vs)}
    maximal = list(nx.find_cliques(nx.complement(G)))
    M = np.zeros((len(maximal),len(vs)),dtype=np.int8)
    for j,S in enumerate(maximal):
        M[j,[ix[v] for v in S]] = 1
    res = linprog(-np.ones(len(vs)),A_ub=M,b_ub=np.ones(len(M)),method="highs-ds")
    if not res.success:
        return None
    adj = [sum(1<<ix[u] for u in G[v]) for v in vs]
    for bound in (1000,10**6,10**9):
        z = [F(float(q)).limit_denominator(bound) for q in res.x]
        den = lcm(*(p.denominator for p in z))
        w = [p.numerator*(den//p.denominator) for p in z]
        if min(w)<0 or not any(w):
            continue
        @cache
        def mwis(rem):
            if not rem:
                return 0
            bit = rem & -rem
            v = bit.bit_length()-1
            return max(mwis(rem^bit), w[v]+mwis((rem^bit)&~adj[v]))
        A = mwis((1<<len(vs))-1)
        W = sum(w)
        if 3*W>8*A:
            return dict(edges=sorted(G.edges()),weights=list(zip(vs,w)),W=W,A=A,D=3*W-8*A)
    return None

graphs = [dual(T) for T in census(N)]
records = [(R,marks(R)) for R in graphs]
if N==22:
    assert (len(records),sum(len(m) for R,m in records),
            sum(k for R,m in records for x,a,k in m))==(525,16228,20692)
end = len(records) if stop is None else min(len(records),stop)
hist,raw,patterns = Counter(),Counter(),Counter()
unresolved,best,witness,next_i = [],None,None,first
for i in range(first,end):
    if monotonic()-start>258:
        break
    R,mm = records[i]
    last = -1
    for x,a,k in mm:
        if x!=last:
            data,last = prepare(R,x),x
        law,issue = certify(R,x,a,data)
        if law is None:
            witness = full_witness(R,x,a)
            if witness is not None:
                print("EXACT COUNTEREXAMPLE",witness,flush=True)
                break
            unresolved.append((i,x,a,issue))
            continue
        t,D,atoms,h = law
        hist[t] += 1
        raw[t] += k
        b,c = sorted(set(R[x])-{a})
        near = sum(bool((set(R[a])&set(R[v]))-{x}) for v in (b,c))
        patterns[near,t] += 1
        score = (t,D,len(atoms),i,x,a)
        if best is None or score<best[0]:
            best = (score,R,h,sorted(atoms.items()))
    if witness is not None:
        break
    next_i = i+1
    if next_i%100==0:
        print("progress",next_i,"seconds",round(monotonic()-start,1),flush=True)

print("completed graph range",first,next_i,"of",len(records),
      "exact simultaneous slack -> (orbits, raw marks)",
      {str(t):(v,raw[t]) for t,v in sorted(hist.items())},
      "orbits by (number of distance-two partners, slack)",
      {(k,str(t)):v for (k,t),v in sorted(patterns.items())},
      "unresolved",len(unresolved),unresolved[:6],flush=True)
if best:
    (t,D,L,i,x,a),R,h,atoms = best
    print("sample adjacency",R,"x,a",x,a,"overlaps in eighths",tuple(map(str,h)),
          "probability denominator",8*D,"atoms (bitmask,numerator)",atoms,flush=True)
```
