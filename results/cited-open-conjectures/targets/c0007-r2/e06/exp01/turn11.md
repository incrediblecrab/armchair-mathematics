```python
from itertools import combinations as cb
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
import gzip, json, time
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start=time.monotonic()
dest=Path(mkdtemp(prefix="ap6-double-cut-",dir="."))
print("artifacts",dest,flush=True)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def adj(n,m):
    g=[0]*n
    for k,(i,j) in enumerate(cb(range(n),2)):
        if m>>k&1:
            g[i]|=1<<j
            g[j]|=1<<i
    return tuple(g)

def mask(g):
    return sum(1<<k for k,(i,j) in enumerate(cb(range(len(g)),2)) if g[i]>>j&1)

def floorred(n):
    return (n-4)*(n-5)//2 if n>=6 else 0

def nxg(g):
    G=nx.Graph()
    G.add_nodes_from(range(len(g)))
    G.add_edges_from((i,j) for i,j in cb(range(len(g)),2) if g[i]>>j&1)
    return G

def comprows(g):
    return tuple(((1<<len(g))-1)^r^(1<<i) for i,r in enumerate(g))

def card(C,P,lits,k,eq=False):
    if k<0 or (eq and k>len(lits)): C.append([]); return
    if not eq and k>=len(lits): return
    if not lits: return
    C.extend((CardEnc.equals if eq else CardEnc.atmost)(
        lits=lits,bound=k,vpool=P,encoding=EncType.seqcounter).clauses)

def certificate(tag,C,proof):
    proof=list(proof or [])
    if not proof or proof[-1].strip()!="0": proof.append("0")
    with Solver(name="g3",bootstrap_with=C) as v:
        adds=0
        for line in proof:
            if line.startswith("d "): continue
            z=list(map(int,line.split())); assert z.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in z]); assert not ok,(tag,adds)
            v.add_clause(z); adds+=1
    raw=("\n".join(proof)+"\n").encode()
    dim=("p cnf %d %d\n"%(max((abs(v) for c in C for v in c),default=0),len(C))
         +"".join(" ".join(map(str,c))+" 0\n" for c in C)).encode()
    for ext,buf in [("drup",raw),("cnf",dim)]:
        (dest/(tag+"."+ext+".gz")).write_bytes(gzip.compress(buf,compresslevel=1,mtime=0))
    return adds

# Rebuild every ordered triangle-free 12-side, including a checked proof
# that the catalogue is complete. Get unordered representatives by edge count.
V=range(12); E=list(cb(V,2)); P=IDPool(); r={p:P.id() for p in E}
C=[[-r[p] for p in cb(u,2)] for u in cb(V,3)]
for a,b,c,d,e,f in cb(V,6):
    C.append([r[p] for p in ((a,f),(b,f),(b,e),(c,e),(c,d))])
for i in V: card(C,P,[v for p,v in r.items() if i in p],5)
bases=defaultdict(list); catalogue=[]
with Solver(name="g4",bootstrap_with=C) as s:
    while s.solve():
        m=set(s.get_model()); z=sum(1<<k for k,p in enumerate(E) if r[p] in m)
        catalogue.append(z); G=nxg(adj(12,z)); key=z.bit_count()
        if not any(nx.is_isomorphic(G,Q) for _,Q in bases[key]): bases[key].append((z,G))
        block=[-v if v in m else v for v in r.values()]
        s.add_clause(block); C.append(block)
with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
    assert not s.solve()
    ca=certificate("T_catalogue",C,s.get_proof())
print("T catalogue",dict(Counter(z.bit_count() for z in catalogue)),
      "base masks",{k:[z for z,_ in ls] for k,ls in bases.items()},
      "checked final exhaustion additions",ca,flush=True)

# A stronger relaxation than prescribing column weights: give each vertex
# of T its complete blue neighbourhood in X. There are at most 2^s
# choices, where s is the number of positive-weight columns. All remaining
# colours are fixed, so red cliques, degree-18 secondary pivots and both
# induced sides can be tested without guessing any order.
@lru_cache(None)
def comps(t,n):
    if n==1: return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in comps(t-i,n-1))

atlas=[]
for A in nx.graph_atlas_g():
    if len(A)!=6: continue
    A=nx.convert_node_labels_to_integers(A)
    G=tuple(sum(1<<j for j in A[i]) for i in range(6))
    au=tuple(tuple(p[i] for i in range(6)) for p in
             nx.algorithms.isomorphism.GraphMatcher(A,A).isomorphisms_iter())
    sub=[]
    for t in range(1,64):
        u=tuple(bits(t)); k=len(u)
        he=sum((G[i]&t).bit_count() for i in u)//2
        sub.append((t,u,k,he,sum((r&t)==t for r in G)))
    atlas.append((G,au,sub))

def outers(a):
    for H,au,sub in atlas:
        h=sum(map(int.bit_count,H))//2; ex=126+a-h-210
        if ex<0 or any(b<floorred(k+1) or (k>=5 and 2*b==k*(k-1)) for t,u,k,b,c in sub): continue
        for z in comps(ex,6):
            w=tuple(x+r.bit_count() for x,r in zip(z,H))
            for t,u,k,b,c in sub:
                sw=sum(w[i] for i in u)
                if 2*b==k*(k-1) and sw<18+c-(0,18,12,5,0)[k]: break
                if a+18*k+b-sw<max(floorred(18+k),floorred(19+k)-18): break
            else:
                if not any(tuple(w[j] for j in p)<w for p in au): yield H,w

def inners(a):
    for J,au,sub in atlas:
        h=sum(map(int.bit_count,J))//2
        if any(b<floorred(k) or (k>=4 and 2*b==k*(k-1)) for t,u,k,b,c in sub): continue
        for base in (28,29):
            ex=base+72-h-a
            if ex<0: continue
            for z in comps(ex,6):
                q=tuple(x+r.bit_count() for x,r in zip(z,J))
                if any(tuple(q[j] for j in p)<q for p in au): continue
                for t,u,k,b,c in sub:
                    sw=sum(q[i] for i in u)
                    if base+12*k+b-sw<floorred(12+k): break
                    if 2*b==k*(k-1) and sw<12+c-(0,12,5,0)[k]: break
                else:
                    # Verify uniqueness of T; used to force a single J
                    # partition for every tight outer pair simultaneously.
                    for t,u,k,b,c in sub:
                        if any(12-k-q[i]+(J[i]&t).bit_count()>5 for i in u): continue
                        if any((J[i]&J[j]&t) or q[i]+q[j]<12-k for i,j in cb(u,2) if J[i]>>j&1): continue
                        raise AssertionError(("nonunique T possible",a,base,J,q,t))
                    yield base,J,q,[p for p in au if all(q[p[i]]==q[i] for i in range(6))]

def projected(a,H,w,base,J,jq,au):
    tight=[(i,j) for i,j in cb(range(6),2) if H[i]>>j&1 and w[i]+w[j]==6]
    if not tight: return
    fixed={i for p in tight for i in p}
    # Need sum_i (number blue from outsider i to T) >= a-90-e(J).
    required=a-90-sum(map(int.bit_count,J))//2
    if sum(w[i] for i in range(6) if i not in fixed)<required: return
    order=[]
    while len(order)<6:
        order.append(min((i for i in range(6) if i not in order),
                         key=lambda i:(-sum(tuple(sorted((i,j))) in tight for j in order),
                                       i not in fixed,w[i],i)))
    im=tuple(tuple(sum(1<<p[j] for j in bits(t)) for t in range(64)) for p in au)
    dom=[[t for t in range(64) if t.bit_count()<=w[i] and
          (i not in fixed or t.bit_count()==w[i])] for i in range(6)]
    Z=[0]*6
    def go(s,autos,needed):
        if needed>sum(w[i] for i in order[s:] if i not in fixed): return
        if s==6:
            X=list(J)+[r<<6 for r in H]+[63]
            for j in range(6): X[j]|=1<<12
            for i,z in enumerate(Z):
                X[6+i]|=63^z
                for j in bits(63^z): X[j]|=1<<(6+i)
            q=jq+tuple(w[i]-Z[i].bit_count() for i in range(6))+(0,)
            yield tuple(X),q
            return
        i=order[s]
        for t in dom[i]:
            if any(p[t]<t for p in autos): continue
            v=w[i]-t.bit_count()
            for j in order[:s]:
                if not H[i]>>j&1: continue
                if w[i]+w[j]==6 and t^Z[j]!=63: break
                vj=w[j]-Z[j].bit_count()
                size=(t|Z[j]).bit_count()+v+vj
                if size<6 or (size==6 and (v or vj)): break
            else:
                Z[i]=t
                yield from go(s+1,tuple(p for p in autos if p[t]==t),needed-v)
    yield from go(0,im,required)

@lru_cache(maxsize=16384)
def xinfo(X):
    er=[0]*8192; cls=[]
    for s in range(1,8192):
        u=s&(s-1); i=(s^u).bit_length()-1; k=s.bit_count()
        h=er[s]=er[u]+(X[i]&u).bit_count()
        if h<floorred(k): return None
        if 2*h==k*(k-1):
            if k>=5: return None
            cls.append((s,k,sum((r&s)==s for r in X)))
    return tuple(cls)

def filterx(base,X,q):
    if any(12-q[i]+r.bit_count()>18 for i,r in enumerate(X)): return False
    for i,r in enumerate(X):
        if q[i] or r.bit_count()!=6: continue
        a=base+sum(12-q[j]+(X[j]&r).bit_count()/2 for j in bits(r))
        if not 92<=a<=94: return False
    cls=xinfo(X)
    if cls is None: return False
    if any(max(0,12-sum(q[i] for i in bits(t)))+c>(0,18,12,5,0)[k] for t,k,c in cls): return False
    er=[0]*8192; qs=[0]*8192
    for t in range(1,8192):
        u=t&(t-1); i=(t^u).bit_length()-1; k=t.bit_count()
        h=er[t]=er[u]+(X[i]&u).bit_count()
        z=qs[t]=qs[u]+q[i]
        if base+12*k+h-z<floorred(12+k): return False
    return True

# Retain all orders of X implicitly, but collapse uncoloured isomorphic Xs
# before SAT; move each weight vector by the actual isomorphism.
buckets=defaultdict(list); reps=[]; weights=defaultdict(set)
def register(base,X,q):
    Q=nxg(X); sig=tuple(sorted((v.bit_count(),tuple(sorted(X[j].bit_count() for j in bits(v)))) for v in X))
    for k,G in buckets[sig]:
        iso=nx.algorithms.isomorphism.GraphMatcher(Q,G)
        if iso.is_isomorphic():
            remap=[0]*13
            for i,j in iso.mapping.items(): remap[j]=q[i]
            weights[k,base].add(tuple(remap)); return
    k=len(reps); reps.append(X); buckets[sig].append((k,Q)); weights[k,base].add(q)

prev=Path("ap6-210-tight-qp8hwb5h/weighted-X.json.gz")
if prev.is_file():
    raw=gzip.decompress(prev.read_bytes())
    assert sha256(raw).hexdigest()=="bdbcf53e628f1262651029e69fa59b7ecb2923375f20a4fcf947d59964184275"
    for base,m,q,orig in json.loads(raw): register(base,adj(13,int(m,16)),tuple(q))
    todo=(94,)
else:
    todo=(92,93,94)
for a in todo:
    inn=list(inners(a)); stat=Counter()
    for H,w in outers(a):
        if not any(H[i]>>j&1 and w[i]+w[j]==6 for i,j in cb(range(6),2)): continue
        stat["tight outer"]+=1
        for base,J,jq,au in inn:
            for X,q in projected(a,H,w,base,J,jq,au):
                stat["projected"]+=1
                if filterx(base,X,q):
                    stat["passed"]+=1; register(base,X,q)
    print("a",a,dict(stat),"cumulative unweighted X shapes",len(reps),
          "weighted vectors",sum(map(len,weights.values())),"elapsed",round(time.monotonic()-start,1),flush=True)

rows=[(hex(mask(X)),{str(b):sorted(weights[k,b]) for b in (28,29) if weights[k,b]})
      for k,X in enumerate(reps)]
raw=json.dumps(rows,separators=(",",":")).encode()
(dest/"all-tight-X.json.gz").write_bytes(gzip.compress(raw,mtime=0))
print("complete tight-side projection digest",sha256(raw).hexdigest(),flush=True)

def orderclauses(P,C,R,one,twins):
    n=len(R); V=range(n); lt=[[0]*n for _ in V]
    for i,j in cb(V,2):
        lt[i][j]=P.id(); lt[j][i]=-lt[i][j]
    for i,j,k in cb(V,3):
        C.extend([[-lt[i][j],-lt[j][k],lt[i][k]],[lt[i][j],lt[j][k],-lt[i][k]]])
    for i,j in twins: C.append([lt[i][j]])
    N=[tuple(j for j in V if i!=j and R[i][j]!=one) for i in V]
    def add(*ls): C.append([x for x in ls if x!=-one])
    L={}; S={}
    for i in V:
        for j in N[i]:
            L[i,j]=P.id(); S[i,j]=P.id()
            for z in N[i]:
                if z!=j:
                    add(R[i][z],-lt[z][j],L[i,j])
                    add(R[i][z],-lt[i][z],-lt[z][j],S[i,j])
    for i in V:
        for j in N[i]:
            F=P.id()
            for f in N[i]:
                if f!=j: add(R[i][f],-lt[j][f],-L[f,i],F)
            for c in N[j]:
                if c!=i: add(R[i][j],-lt[i][j],-F,R[j][c],-lt[i][c],-S[c,j])
    return lt

def twins(g):
    return [(i,j) for i,j in cb(range(len(g)),2) if not (g[i]^g[j])&~((1<<i)|(1<<j))]

def fixedorder(X,tag):
    P=IDPool(); one=P.id(); C=[[one]]
    R=[[one if r>>j&1 else -one for j in range(len(X))] for r in X]
    orderclauses(P,C,R,one,twins(X))
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        if s.solve(): return True,0
        return False,certificate(tag,C,s.get_proof())

# Bitmask of a vertex's blue X-neighbours. For a red pair in T the
# common red part of X must itself be an ordered triangle-free avoider.
# Apply the COMPLETE unordered 12-side catalogue when that part has 12.
iso12={}
def valid_common(X,U):
    k=U.bit_count()
    if k>12: return False
    d=[(X[i]&U).bit_count() for i in bits(U)]
    if max(d,default=0)>5 or sum(d)<2*floorred(k): return False
    if any(X[i]&X[j]&U for i,j in cb(bits(U),2) if X[i]>>j&1): return False
    if k!=12: return True
    key=X,U
    if key not in iso12:
        H=nxg(X).subgraph(list(bits(U)))
        iso12[key]=any(nx.is_isomorphic(H,G) for _,G in bases[sum(d)//2])
    return iso12[key]

def full(T,X,vecs,tag):
    P=IDPool(); one=P.id(); C=[[one]]
    R=[[-one]*25 for _ in range(25)]
    for off,G in ((0,T),(12,X)):
        for i,j in cb(range(len(G)),2): R[off+i][off+j]=R[off+j][off+i]=one if G[i]>>j&1 else -one
    active=[j for j in range(13) if any(q[j] for q in vecs)]
    for i in range(12):
        for j in range(13): R[i][12+j]=R[12+j][i]=P.id() if j in active else one
    sel=[P.id() for q in vecs]; C.append(sel)
    for j in active:
        v=[-R[i][12+j] for i in range(12)]
        for w in sorted({q[j] for q in vecs}):
            u=P.id()
            for z,q in zip(sel,vecs):
                if q[j]==w: C.append([-z,u])
            cc=[]; card(cc,P,v,w,True); C.extend([[-u]+c for c in cc])
    # Enumerate row masks only when they are contained in a selectable
    # support, not in the much larger union of all support masks.
    dom=set()
    for q in vecs:
        t=sum(1<<j for j in active if q[j]); z=t
        while True:
            dom.add(z)
            if not z: break
            z=(z-1)&t
    cls=xinfo(X); xfull=8191
    dlist=sorted(t for t in dom if all(t&s for s,k,c in cls if k==4))
    compat={(u,v):valid_common(X,xfull^(u|v)) for i,u in enumerate(dlist) for v in dlist[i:]}
    row=[]
    for i in range(12):
        rr={}
        for t in dlist:
            if 13-t.bit_count()+T[i].bit_count()>18: continue
            z=rr[t]=P.id()
            for j in active: C.append([-z,-R[i][12+j] if t>>j&1 else R[i][12+j]])
        row.append(rr); C.append(list(rr.values()))
    for i,j in cb(range(12),2):
        if not T[i]>>j&1: continue
        for u,p in row[i].items():
            allowed=[v for v,q in row[j].items() if compat[min(u,v),max(u,v)]]
            C.append([-p]+[row[j][v] for v in allowed])
    # If a degree-five vertex in T has zero cut-blue neighbours, its
    # 18-side contains all X and exactly its five independent red
    # neighbours in T. Its edge count is e(X)+65 minus their cut blue.
    ex=sum(map(int.bit_count,X))//2
    for i in range(12):
        if T[i].bit_count()!=5 or 0 not in row[i]: continue
        ls=[-R[j][12+k] for j in bits(T[i]) for k in active]
        for k,sgn in [(ex+65-92,1),(len(ls)-(ex+65-94),-1)]:
            cc=[]; card(cc,P,[sgn*v for v in ls],k)
            C.extend([[-row[i][0]]+c for c in cc])
    # A T singleton with a red X four-clique and a T edge with an X
    # triangle are the only mixed K5 possibilities; both are ruled
    # out by the row domains and compatibility relation.
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(3500); ans=s.solve_limited()
        if ans is False: return "unordered UNSAT",certificate(tag+"_u",C,s.get_proof())
    st=twins(T)+[(i+12,j+12) for i,j in twins(X) if all(q[i]==q[j] for q in vecs)]
    lt=orderclauses(P,C,R,one,st)
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(18000); ans=s.solve_limited()
        if ans is False: return "ordered UNSAT",certificate(tag+"_o",C,s.get_proof())
        if ans is None: return "UNKNOWN",s.accum_stats()["conflicts"]
        m=set(s.get_model())
        o=sorted(range(25),key=lambda i:sum(lt[j][i] in m for j in range(25) if i!=j))
        red={p for p in cb(range(25),2) if R[o[p[0]]][o[p[1]]] in m}
        k5=sum(all(p in red for p in cb(u,2)) for u in cb(range(25),5))
        ap=sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d))) for a,b,c,d,e,f in cb(range(25),6))
        deg=max(sum(i in p for p in red) for i in range(25))
        assert (len(red),k5,ap,deg)==(210,0,0,18)
        return "MODEL",(hex(sum(1<<k for k,p in enumerate(cb(range(25),2)) if p in red)),k5,ap,deg)

counts=Counter(); adds=Counter(); tests=[]; pending=[]; model=False
for i,X in enumerate(reps):
    ok,proof=fixedorder(X,"X%d"%i)
    counts["X orderable" if ok else "X UNSAT"]+=1; adds["X"]+=proof
    if ok:
        for b in (28,29):
            if weights[i,b]:
                for bm,G in bases[b]: tests.append((i,b,bm))
print("X checks",dict(counts),"full groups",len(tests),"elapsed",round(time.monotonic()-start,1),flush=True)
for ix,(i,b,bm) in enumerate(tests):
    if time.monotonic()-start>255:
        pending+=tests[ix:]; break
    status,data=full(adj(12,bm),reps[i],sorted(weights[i,b]),"G%d_%x"%(i,bm))
    counts[status]+=1
    if "UNSAT" in status: adds[status]+=data
    elif status=="MODEL":
        print("directly verified on 53130 five-sets, 177100 six-sets",data,flush=True)
        model=True; break
    else: pending.append((i,b,bm))
    if ix%25==24: print("full groups",ix+1,dict(counts),"elapsed",round(time.monotonic()-start,1),flush=True)
print("tight a=92,93,94 outcomes",dict(counts),"checked additions",dict(adds),"model",model,
      "remaining",len(pending),pending[:35],"elapsed",round(time.monotonic()-start,1),flush=True)
```
