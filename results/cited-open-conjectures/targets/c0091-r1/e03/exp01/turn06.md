```python
import itertools as I, time, base64, zlib
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

t0=time.monotonic()
def parents():
    D={4:[nx.complete_graph(4)]}
    for n in (6,8,10,12):
        out=[]; buckets=defaultdict(list)
        def add(h):
            key=tuple(sorted(tuple(sorted(d.values())) for _,d in nx.all_pairs_shortest_path_length(h)))
            if any(nx.is_isomorphic(h,g) for g in buckets[key]): return
            buckets[key].append(h); out.append(h)
        for g in D[n-2]:
            for (a,b),(c,d) in I.combinations(g.edges(),2):
                h=g.copy(); h.remove_edges_from([(a,b),(c,d)])
                h.add_edges_from([(a,n-2),(b,n-2),(c,n-1),(d,n-1),(n-2,n-1)])
                add(h)
        for g in D.get(n-4,[]):
            a,b,c,d=range(n-4,n)
            for x,y in g.edges():
                h=g.copy(); h.remove_edge(x,y)
                h.add_edges_from([(x,a),(y,b),(a,c),(a,d),(b,c),(b,d),(c,d)])
                add(h)
        for i in range(4,(n-2)//2+1,2):
            for g,h in I.product(D[i],D[n-2-i]):
                for (a,b),(c,d) in I.product(g.edges(),h.edges()):
                    u=nx.union(g,nx.relabel_nodes(h,{v:v+i for v in h}))
                    u.remove_edges_from([(a,b),(c+i,d+i)])
                    u.add_edges_from([(a,n-2),(b,n-2),(c+i,n-1),(d+i,n-1),(n-2,n-1)])
                    add(u)
        D[n]=out
    assert [len(x) for x in D.values()]==[1,2,5,19,85]
    return D

def cnf(A,k):
    F=[]
    for v,row in enumerate(A):
        X=[1+k*v+a for a in range(k)]
        F.append(X); F.extend([-a,-b] for a,b in I.combinations(X,2))
        for w in row:
            if w>v: F.extend([-a,-(a+k*(w-v))] for a in X)
        if len(row)==1: continue
        assert len(row)==3
        u,w,z=[1+k*q for q in row]
        F.extend([-u-a,-w-a,-z-a] for a in range(k))
        F.extend([-u-a,-w-b,-z-c] for a,b,c in I.permutations(range(k),3))
    return F

def colors(s,A,k):
    M=s.get_model()
    c=[next(a for a in range(k) if M[k*v+a]>0) for v in range(len(A))]
    for v,row in enumerate(A):
        seen={c[w] for w in row}
        assert c[v] not in seen and (len(row)==1 or len(seen)==2)
    return c

@lru_cache(None)
def norm(t):
    d={a:i for i,a in enumerate(dict.fromkeys(t))}
    return tuple(d[a] for a in t)

U={k:sorted({norm(t) for t in I.product(range(k),repeat=6) if all(t[i]!=t[i+1] for i in (0,2,4))})
   for k in (4,5)}
IX={k:{s:i for i,s in enumerate(u)} for k,u in U.items()}
PS=list(I.permutations(range(3)))
PM={(k,p):[IX[k][norm(tuple(a for j in p for a in s[2*j:2*j+2]))] for s in U[k]]
    for k in U for p in PS}
reps={}
def register(g,t):
    n=len(g); A=[sorted(g[v]) for v in range(n)]+[[u] for u in t]
    for j,u in enumerate(t): A[u].append(n+j)
    B=[v for j in range(3) for v in (n+j,t[j])]
    masks={}
    for k in U:
        mask=0
        with Glucose4(bootstrap_with=cnf(A,k)) as s:
            for i,p in enumerate(U[k]):
                if s.solve(assumptions=[1+k*v+a for v,a in zip(B,p)]):
                    col=colors(s,A,k)
                    assert tuple(col[v] for v in B)==p
                    mask|=1<<i
        masks[k]=mask
    for p in PS:
        sig=tuple(sum(1<<j for i,j in enumerate(PM[k,p]) if masks[k]>>i&1) for k in (4,5))
        reps.setdefault(sig,(g,tuple(t[j] for j in p)))

register(nx.empty_graph(1),(0,0,0))
for gs in parents().values():
    for g in gs:
        aut=list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
        for v in sorted(g):
            if any(f[v]<v for f in aut): continue
            h=g.copy(); h.remove_node(v)
            if nx.is_connected(h):
                h=nx.convert_node_labels_to_integers(h,ordering='sorted')
                register(h,tuple(sorted(v for v in h if h.degree(v)==2)))
assert len(reps)==775

def minima(items):
    out=[]
    for a in sorted(set(items),key=lambda q:(q.bit_count(),q)):
        if not any((c&a)==c for c in out): out.append(a)
    return out

# Fix the *actual* six endpoint colours at a tile in a rainbow witness.
# Among tiles accepting that state, only inclusion-minimal four-relations
# matter: replacing a tile preserves the witness and cannot introduce a four.
sources={}
reduced=defaultdict(int)
relaxed=defaultdict(int)
sizes=Counter()
for i in range(len(U[5])):
    eligible={}
    for (a,b),g in reps.items():
        if b>>i&1: eligible.setdefault(a,g)
    if not eligible: continue
    ms=minima(eligible)
    sizes[len(ms)]+=1
    common=ms[0]
    for a in ms:
        common&=a
        reduced[a]|=1<<i
        sources[a,i]=eligible[a]
    relaxed[common]|=1<<i
print("original pairs",len(reps),"unconditional four minima",len(minima(a for a,b in reps if b)),
      "conditional minima counts across five-states",sorted(sizes.items()),
      "distinct minimal four-relations",len(reduced),"intersection-relaxation types",len(relaxed),
      "elapsed",round(time.monotonic()-t0,1),flush=True)

S={k:list(I.permutations(range(k),2)) for k in U}
P=sorted((p for p in I.product(range(4),repeat=5) if all(p[i]!=p[i-1] for i in range(5))
          and norm(p)==p),key=lambda p:(-len(set(p)),p))
ORD=[(0,1,2,3,4),(0,1,2,4,3),(0,1,3,4,2),(0,2,4,1,3)]
assert len(P)==10
@lru_cache(None)
def orbitids(k,e,a,b,u,v):
    x,y=S[k][u]; z,w=S[k][v]
    return tuple(IX[k][norm((x,y,w,z,e,c))] for c in range(k)
                 if c!=e and (c!=a if a==b else c in (a,b)))

def materialize(o,A,chosen,cuts):
    T=[]; G=[]
    for j,r in enumerate(chosen):
        i=o.index(j)
        ids=orbitids(5,i,(i-1)%5,(i+1)%5,cuts[j],cuts[(j+1)%5])
        state=next(q for q in ids if (A[r],q) in sources)
        g,t=sources[A[r],state]
        off=len(G); G.extend([sorted(off+w for w in g[v]) for v in range(len(g))])
        T.append(tuple(off+u for u in t))
    n=len(G); G.extend([[] for _ in range(5)])
    def join(u,v): G[u].append(v); G[v].append(u)
    for i,j in enumerate(o):
        join(T[i][1],T[(i+1)%5][0]); join(n+i,n+(i+1)%5); join(n+i,T[j][2])
    G=[sorted(row) for row in G]
    assert all(len(set(row))==len(row)==3 and i not in row for i,row in enumerate(G))
    with Glucose4(bootstrap_with=cnf(G,5)) as s:
        assert s.solve(assumptions=[1+5*(n+i)+i for i in range(5)])
        w=colors(s,G,5)
    F=cnf(G,4)
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        assert not s.solve()
        proof=s.get_proof()
    print('HIT sorted adjacency',G,'five witness',w,'four clauses',len(F),'DRAT lines',len(proof),flush=True)
    print('DRAT zlib/base64',base64.b64encode(zlib.compress(('\n'.join(proof)+'\n').encode())).decode(),flush=True)
    raise SystemExit

def design(o,types,seconds,real):
    end=time.monotonic()+seconds
    A=sorted(types); R=len(A); ALL=(1<<R)-1
    basis={k:[sum(1<<j for j,a in enumerate(A) if (a if k==4 else types[a])>>i&1)
              for i in range(len(U[k]))] for k in U}
    def matrices(k,p):
        mats=[]
        for j in range(5):
            i=o.index(j); L=len(S[k]); mat=[]
            for u in range(L):
                row=[]
                for v in range(L):
                    M=0
                    for q in orbitids(k,p[i],p[i-1],p[(i+1)%5],u,v): M|=basis[k][q]
                    row.append(M)
                mat.append(row)
            mats.append(mat)
        return mats
    H=matrices(5,tuple(range(5)))
    H4=[matrices(4,p) for p in P]
    # Store frequently reusable tile-support sets as integer indices.
    sets=list(sorted({M for Mj in H4 for pos in Mj for row in pos for M in row}))
    indices={M:i for i,M in enumerate(sets)}
    ids=np.array([[[[indices[M] for M in row] for row in pos] for pos in Mj] for Mj in H4])
    weights=np.array([[np.log(M.bit_count()) if M>>r&1 else -np.inf for M in sets] for r in range(R)])
    pool=IDPool()
    with Glucose4() as s:
        def one(key,n):
            X=[pool.id((key,i)) for i in range(n)]
            s.append_formula(CardEnc.equals(X,bound=1,vpool=pool,encoding=EncType.seqcounter).clauses)
            return X
        X=[one(('tile',j),R) for j in range(5)]
        T=[one(('cut',j),20) for j in range(5)]
        @lru_cache(None)
        def supp(j,M):
            z=pool.id(('supp',j,M))
            if M.bit_count()>R//2: m,y=ALL^M,-z
            else: m,y=M,z
            lits=[X[j][i] for i in range(R) if m>>i&1]
            for v in lits: s.add_clause([-v,y])
            s.add_clause([-y]+lits)
            return z
        for j,mat in enumerate(H):
            for u,row in enumerate(mat):
                for v,M in enumerate(row):
                    if M==ALL: continue
                    cl=[-T[j][u],-T[(j+1)%5][v]]
                    if M: cl.append(supp(j,M))
                    s.add_clause(cl)
        designs=blocks=0
        while time.monotonic()<end:
            s.conf_budget(3000)
            ans=s.solve_limited()
            if ans is None: continue
            if not ans:
                print(o,'actual' if real else 'relaxation','UNSAT','witness tuples',designs,
                      'four-cover rectangles',blocks,'conflicts',s.accum_stats()['conflicts'],flush=True)
                return False
            pos={v for v in s.get_model() if v>0}
            sel=[next(i for i,v in enumerate(row) if v in pos) for row in X]
            cuts=[next(i for i,v in enumerate(row) if v in pos) for row in T]
            designs+=1
            W=[weights[r,ids[:,j]] for j,r in enumerate(sel)]
            dp=W[0]; back=[]
            for j in range(1,5):
                step=dp[:,:,:,None]+W[j][:,None,:,:]
                back.append(step.argmax(axis=2))
                dp=step.max(axis=2)
            diag=np.diagonal(dp,axis1=1,axis2=2)
            any4=False
            for pi in range(len(P)):
                u=int(diag[pi].argmax())
                if not np.isfinite(diag[pi,u]): continue
                any4=True
                cut=[u]*6
                for j in (4,3,2,1): cut[j]=int(back[j-1][pi,u,cut[j+1]])
                rect=[H4[pi][j][cut[j]][cut[j+1]] for j in range(5)]
                assert all(M>>r&1 for M,r in zip(rect,sel))
                s.add_clause([-supp(j,M) for j,M in enumerate(rect) if M!=ALL])
                blocks+=1
            if not any4:
                print(o,'actual' if real else 'relaxation','SAT','designs',designs,'rectangles',blocks,
                      'selected four-state counts',[A[r].bit_count() for r in sel],flush=True)
                if real: materialize(o,A,sel,cuts)
                return True
        print(o,'actual' if real else 'relaxation','UNRESOLVED','designs',designs,'rectangles',blocks,
              'conflicts',s.accum_stats()['conflicts'],flush=True)
        return None

for o in ORD:
    if design(o,relaxed,5,False) is not False:
        design(o,reduced,57,True)
print('elapsed',round(time.monotonic()-t0,1),flush=True)
```
