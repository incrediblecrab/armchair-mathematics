```python
from itertools import product, combinations
from collections import defaultdict, Counter
from functools import reduce
from operator import or_, and_
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

I = tuple(range(5))
def wheel(r,h):
    return [(v,r[(i+1)%5],h) for i,v in enumerate(r)]
cap = wheel(I,5)
jun = wheel((0,1,2,6,5),7) + wheel((0,5,6,3,4),8) + [(2,3,6)]

# All-rainbow cores are a sufficient, marking-independent subrelation.
# Retain a realizing interior assignment for each distinct exact mask row.
def table(faces):
    n = 1 + max(map(max,faces))
    adj = [set() for _ in range(n)]
    for a,b,c in faces:
        adj[a].update((b,c)); adj[b].update((a,c)); adj[c].update((a,b))
    edges = [(i,j) for i in range(n) for j in adj[i] if i<j]
    out = {}
    for c in product(range(4), repeat=n):
        if any(c[i]==c[j] for i,j in edges):
            continue
        m = tuple(reduce(or_,(1<<c[j] for j in nb),0) for nb in adj)
        if all(m[i].bit_count() >= min(3,len(adj[i])) for i in range(5,n)):
            out.setdefault((c[:5],m[:5]),c[5:])
    return [(w,m,e) for (w,m),e in out.items()]

C,J = table(cap),table(jun)
print("All-rainbow exact (word, five-mask) rows and distinct words:",
      [(len(T),len({w for w,m,e in T})) for T in (C,J)],flush=True)
capm = {w:m for w,m,e in C}
assert len(capm)==len(C)==120
single = {w:next(i for i in I if w.count(w[i])==1) for w in capm}
dominates = {w for w,m,e in J if w in capm and
             all((a&b)==a for a,b in zip(capm[w],m))}
assert all(w in dominates for w in capm if single[w]!=0)

pent = [tuple(10+j for j in range(p,10,2)) for p in (0,1)]
pent += [(i,(i+1)%10,(i+2)%10,10+(i+2)%10,10+i) for i in range(10)]
F=[]; k=20
for f in pent:
    if 0 in f:
        f=tuple(k if v==0 else v for v in f); k+=1
    F.append(f)
V=sorted(set().union(*F))

def baseline():
    seen=set(); seq=[]; left=set(range(len(F)))
    while left:
        j=max(left,key=lambda j:(len(seen.intersection(F[j])),-j))
        left.remove(j); f=F[j]
        old=[i for i in I if f[i] in seen]; new=[i for i in I if f[i] not in seen]
        lookup=defaultdict(list)
        for w,m in capm.items():
            if not seen and tuple(dict.fromkeys(w))!=(0,1,2): continue
            lookup[tuple(w[i] for i in old)].append(
                (tuple((f[i],w[i]) for i in new),single[w],m))
        seq.append((j,tuple(f[i] for i in old),lookup)); seen.update(f)
    c=[-1]*(max(V)+1); profile=[None]*len(F); s=[-1]*len(F); P=set()
    def visit(i):
        if i==len(seq):
            masks=[0]*len(c)
            for f,m in zip(F,profile):
                for v,a in zip(f,m): masks[v]|=a
            if all(masks[v].bit_count()>=3 for v in V): P.add(tuple(s))
            return
        j,old,lookup=seq[i]
        for new,t,m in lookup.get(tuple(c[v] for v in old),()):
            for v,z in new: c[v]=z
            s[j]=t; profile[j]=m
            visit(i+1)
    visit(0)
    return sorted(P)

def baseline_holes(P):
    k=len(F)//2; tail=list(product(I,repeat=len(F)-k)); full=(1<<len(tail))-1
    def allowed(seq,i):
        bs=[bytearray((len(seq)+7)//8) for _ in I]
        for t,p in enumerate(seq): bs[p[i]][t//8] |= 1<<(t%8)
        return [((1<<len(seq))-1)^int.from_bytes(b,'little') for b in bs]
    B=[allowed(tail,i) for i in range(len(F)-k)]
    suffix=[reduce(and_,(B[i][z] for i,z in enumerate(p[k:])),full) for p in P]
    A=[allowed(P,i) for i in range(k)]
    H=set()
    def visit(pref,avail):
        if len(pref)<k:
            for z in I: visit(pref+(z,),avail&A[len(pref)][z])
        else:
            u=0
            while avail and u!=full:
                b=avail&-avail; avail^=b; u|=suffix[b.bit_length()-1]
            miss=full^u
            while miss:
                b=miss&-miss; miss^=b; H.add(pref+tail[b.bit_length()-1])
    visit((),(1<<len(P))-1)
    return H

P=baseline()
H=baseline_holes(P)
print("Singleton vectors / residual all-junction orientations:",len(P),len(H),flush=True)
assert len(P)==654 and len(H)==92

# 5 denotes a cap. A mixed geometry is missed exactly when *all*
# ways of declaring distinguished ports on its caps were missed.
for i in range(len(F)):
    add={q[:i]+(5,)+q[i+1:] for q in H if q[i]==0 and
         all(q[:i]+(j,)+q[i+1:] in H for j in I)}
    H.update(add)
print("Residual geometries by number of actual caps:",sorted(Counter(q.count(5) for q in H).items()),flush=True)

# Exact table join for every residual geometry, still in the simultaneous-
# marking subrelation. Require a selected incident mask not contained in
# each palette pair. This is equivalent to at least three colors in the union.
pool=IDPool()
pairs=[(1<<a)|(1<<b) for a,b in combinations(range(4),2)]
color={(v,z):pool.id() for v in V for z in range(4)}
act={}; records={}; support=defaultdict(list)
def amo(s,ids):
    if len(ids)<=5:
        for a,b in combinations(ids,2): s.add_clause([-a,-b])
    else:
        s.append_formula(CardEnc.atmost(lits=ids,bound=1,vpool=pool,
                                       encoding=EncType.seqcounter).clauses)

def verify(q,pos):
    c={v:next(z for z in range(4) if color[v,z] in pos) for v in V}
    boundary=tuple(c[v] for v in V)
    triangles=[]; extensions=[]; nxt=max(V)+1; joined={v:0 for v in V}
    for i,t in enumerate(q):
        f=F[i]; r=f if t==5 else f[t:]+f[:t]
        [(w,m,e)]=[(w,m,e) for a,w,m,e in records[i,t] if a in pos]
        assert tuple(c[v] for v in r)==w
        for v,b in zip(r,m): joined[v]|=b
        verts=r+tuple(range(nxt,nxt+len(e)))
        for v,z in zip(verts[5:],e): c[v]=z
        nxt+=len(e); extensions.append(e)
        triangles.extend(tuple(verts[a] for a in tri) for tri in (cap if t==5 else jun))
    adj={v:set() for v in c}
    for tri in triangles:
        assert len({c[v] for v in tri})==3
        for a,b in combinations(tri,2): adj[a].add(b); adj[b].add(a)
    masks={v:reduce(or_,(1<<c[u] for u in nb),0) for v,nb in adj.items()}
    assert all(len(adj[v])>=3 and m.bit_count()>=min(3,len(adj[v])) for v,m in masks.items())
    assert all(joined[v]==masks[v] for v in V)
    return boundary,extensions,tuple(joined[v] for v in V)

with Solver(name='g4') as sol:
    for v in V:
        ids=[color[v,z] for z in range(4)]
        sol.add_clause(ids); amo(sol,ids)
    sol.add_clause([color[F[0][0],0]]); sol.add_clause([color[F[0][1],1]])
    for i,f in enumerate(F):
        choices=sorted({q[i] for q in H}); acts=[]
        for t in choices:
            a=act[i,t]=pool.id(); acts.append(a)
            r=f if t==5 else f[t:]+f[:t]
            rows=[]; rec=records[i,t]=[]
            for w,m,e in (C if t==5 else J):
                x=pool.id(); rows.append(x); rec.append((x,w,m,e))
                sol.add_clause([-x,a])
                for v,z,b in zip(r,w,m):
                    sol.add_clause([-x,color[v,z]])
                    for pair in pairs:
                        if b & ~pair: support[v,pair].append(x)
            sol.add_clause([-a]+rows); amo(sol,rows)
        sol.add_clause(acts); amo(sol,acts)
    for v in V:
        for pair in pairs: sol.add_clause(support[v,pair])
    failed=[]; passed=Counter(); example=None
    for q in sorted(H):
        if sol.solve(assumptions=[act[i,t] for i,t in enumerate(q)]):
            cert=verify(q,{x for x in sol.get_model() if x>0})
            passed[q.count(5)]+=1
            if example is None: example=(q,cert)
        else:
            failed.append(q)
    print("Individually verified residual joins by cap count:",sorted(passed.items()))
    print("First residual witness (q, (scaffold colors, per-face interiors, scaffold masks)):",
          example)
    print("Residuals still lacking a simultaneous-marking witness:",len(failed),failed[:8])
```
