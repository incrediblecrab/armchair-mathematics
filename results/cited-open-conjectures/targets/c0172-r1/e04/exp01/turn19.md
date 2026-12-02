```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22

# Retry the mixed square/pentagon annuli without requiring properness
# between consecutive rims. A prefix promises some boundary color profiles,
# not one coloring for all markings. A centered rainbow face saturates its
# three corners; a bare face imposes NO inequality.
t0 = monotonic()
C = range(4)
widths = (4,5)
cap = np.array([15 if m.bit_count()>=3 else m for m in range(16)],dtype=np.uint8)
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def canon(c):
    d=tuple(dict.fromkeys(c))
    return tuple(d.index(a) for a in c)
def proper(c): return all(a!=b for a,b in zip(c,c[1:]+c[:1]))
def dih(n): return [tuple((a+j*d)%n for j in range(n)) for a in range(n) for d in (1,-1)]

@lru_cache(None)
def geometry(p,q):
    unique=set()
    for ones in combinations(range(p+q),p):
        for off in range(q):
            i,j,F=0,off,[]
            for t in range(p+q):
                if t in ones:
                    F.append((i,(i+1)%p,p+j))
                    i=(i+1)%p
                else:
                    F.append((i,p+j,p+(j+1)%q))
                    j=(j+1)%q
            top=p+q
            fs=F+[(top,v,(v+1)%p) for v in range(p)]+[
                (top+1,p+v,p+(v+1)%q) for v in range(q)]
            if len({tuple(sorted(f)) for f in fs})!=len(fs): continue
            E=Counter(tuple(sorted(e)) for f in fs for e in combinations(f,2))
            if any(z!=2 for z in E.values()): continue
            N=[set() for _ in range(top+2)]
            for a,b in E: N[a].add(b); N[b].add(a)
            if min(map(len,N))<4 or any(len(N[a]&N[b])!=2 for a,b in E): continue
            unique.add(min(tuple(sorted(tuple(sorted(v if v<p else p+d[v-p] for v in f))
                               for f in F)) for d in dih(q)))
    return sorted(unique)

# Profile modes: rim-neighbor colors only (-3); all saturated (-2);
# a common missing fourth color at every corner (-1), or everywhere but j.
# "Supply fourth" allows already-saturated corners as well.
allc={n:list(product(C,repeat=n)) for n in widths}
shapes={n:sorted({canon(c) for c in allc[n] if proper(c)}) for n in widths}
S={}
for n in widths:
    S[n]=[(c,m) for c in shapes[n] for m in
          ((-3,-2,-1,*range(n)) if len(set(c))==3 else (-3,-2))]
ids={n:{s:i for i,s in enumerate(S[n])} for n in widths}
def requirements(c,m):
    n=len(c)
    a=[(1<<c[j-1])|(1<<c[(j+1)%n]) for j in range(n)]
    if m==-2: return [15]*n
    if m!=-3:
        z,=set(C)-set(c)
        for j in range(n):
            if j!=m: a[j]=int(cap[a[j]|(1<<z)])
    return a
initial={}
for n in widths:
    # Every mask on a wheel admits each listed profile: fix a proper
    # three-colored rim, use its missing color at the hub, then add centers.
    initial[n]=sum(1<<i for i,(cs,m) in enumerate(S[n]) if len(set(cs))==3 and m!=-2)
assert max(map(len,S.values()))<63
print("boundary profile types",[(n,len(S[n]),initial[n].bit_count()) for n in widths],flush=True)

@lru_cache(None)
def masksets(f):
    count=1<<f
    full=(1<<count)-1
    cols=[sum(1<<m for m in range(count) if m>>j&1) for j in range(f)]
    sub=[full]*count
    for r in range(count-2,-1,-1):
        bit=~r&(r+1)
        sub[r]=sub[r|bit]&~cols[bit.bit_length()-1]
    return full,sub

def build(p,q,F):
    f=p+q
    nm=1<<f
    full,sub=masksets(f)
    inc=[sum(1<<j for j,t in enumerate(F) if v in t) for v in range(f)]
    hit=[full^sub[(nm-1)^x] for x in inc]
    sat=[full]
    for v in range(f): sat += [a&hit[v] for a in sat]
    N=[set() for _ in range(f)]
    for tri in F:
        for a,b in combinations(tri,2): N[a].add(b); N[b].add(a)
    M=np.zeros((nm,len(S[p])),dtype=np.uint64)
    outer=np.array(allc[q],dtype=np.uint8)
    byshape={cs:np.array([i for i,c in enumerate(allc[q]) if canon(c)==cs])
             for cs in shapes[q]}
    for cs in shapes[p]:
        colors=np.column_stack([np.full(len(outer),a,dtype=np.uint8) for a in cs]+
                               [outer[:,j] for j in range(q)])
        vals=1<<colors
        new=np.column_stack([np.bitwise_or.reduce(vals[:,[u for u in N[v] if u>=p]],axis=1)
                             for v in range(p)])
        seen=cap[np.column_stack([np.bitwise_or.reduce(vals[:,list(N[v])],axis=1)
                                  for v in range(p,f)])]
        R=np.zeros(len(outer),dtype=np.uint32)
        for j,(a,b,c) in enumerate(F):
            ok=(colors[:,a]!=colors[:,b])&(colors[:,b]!=colors[:,c])&(colors[:,c]!=colors[:,a])
            R|=ok.astype(np.uint32)<<j
        def violations(a,offset):
            return sum(a[:,j].astype(np.uint32)<<(j+offset) for j in range(a.shape[1]))
        outerbad=violations(seen!=15,p)
        cols=[]
        for oc,mode in S[q]:
            ii=byshape[oc]
            if mode==-3:
                bad=np.zeros(len(ii),dtype=np.uint32)
            elif mode==-2:
                bad=outerbad[ii]
            else:
                missing=15 ^ np.bitwise_or.reduce((1<<outer[ii]),axis=1)
                noextra=(seen[ii]&missing[:,None])==0
                if mode>=0: noextra[:,mode]=False
                bad=violations(noextra,p)
            cols.append((ii,(R[ii]<<f)|bad))
        cols.append((slice(None),(R<<f)|outerbad))  # accept without requiring proper rim
        for i,(pattern,mode) in enumerate(S[p]):
            if pattern!=cs: continue
            req=np.array(requirements(cs,mode),dtype=np.uint8)
            oldbad=violations(cap[new|req]!=15,0)
            maps=[]
            for ii,base in cols:
                ks=np.unique(base|oldbad[ii])
                W=0
                for a in ks[::-1]:
                    a=int(a)
                    W |= sub[a>>f]&sat[a&(nm-1)]
                    if W==full: break
                maps.append(W.to_bytes(nm//8,"little"))
            arr=np.unpackbits(np.frombuffer(b"".join(maps),dtype=np.uint8).reshape(len(maps),-1),
                              axis=1,bitorder="little")
            for j,row in enumerate(arr):
                M[:,i]|=row.astype(np.uint64)<<j
    return M

mats={}
for p,q in product(widths,repeat=2):
    mats[p,q]=np.concatenate([build(p,q,F) for F in geometry(p,q)])
    print("prepared input/output widths, strip/mask transitions, elapsed",
          p,q,len(mats[p,q]),round(monotonic()-t0,1),flush=True)

rot={}
for n in widths:
    rot[n]=[tuple(1<<ids[n][canon(tuple(c[i] for i in d)),d.index(m) if m>=0 else m]
                 for c,m in S[n]) for d in dih(n)]
@lru_cache(None)
def orbit(n,B):
    ii=tuple(bits(B))
    return tuple(sum(r[i] for i in ii) for r in rot[n])
def insert(pool,n,B,path):
    o=orbit(n,B)
    b=min(o)
    if any(v&b==v for a,_ in pool for v in orbit(n,a)): return
    pool[:]=[(a,h) for a,h in pool if not any(v&a==v for v in o)]
    pool.append((b,path[:-1]+(path[-1]+(o.index(b),),)))

basis={n:[(initial[n],())] for n in widths}
expanded=set()
gap=None
for rnd in range(40):
    todo=[(p,B,path) for p in widths for B,path in basis[p] if (p,B) not in expanded]
    if not todo: break
    for p,B,path in todo:
        expanded.add((p,B))
        for q in widths:
            f=p+q
            last=1<<len(S[q])
            A=np.bitwise_or.reduce(mats[p,q][:,list(bits(B))],axis=1)
            bad=np.flatnonzero((A&last)==0)
            if len(bad) and gap is None:
                j=int(bad[0])
                gap=path+((p,q,j>>f,j&((1<<f)-1),0),)
            vals,which=np.unique(A&np.uint64(last-1),return_index=True)
            for value,j in sorted(zip(vals,which),key=lambda x:int(x[0]).bit_count()):
                j=int(j)
                insert(basis[q],q,int(value),path+((p,q,j>>f,j&((1<<f)-1)),))
        if gap or monotonic()-t0>235: break
    print("round",rnd+1,"basis",tuple(len(basis[n]) for n in widths),
          "expanded",len(expanded),"elapsed",round(monotonic()-t0,1),flush=True)
    if gap or monotonic()-t0>235: break

complete=not gap and all((p,B) in expanded for p in widths for B,path in basis[p])
print("invariant closed with every final mask colorable",complete,"restricted gap",gap)
if complete:
    print("minimal prefix palette sizes",
          {n:sorted(B.bit_count() for B,path in basis[n]) for n in widths})
    print("verified inductive strip/mask cases",
          sum(len(basis[p])*len(mats[p,q]) for p,q in mats),flush=True)
elif gap:
    # Test the particular failure with the unrestricted definition, for
    # every possible marking of its initial wheel. No profile assumptions.
    p=gap[0][0]
    rim=tuple(range(p))
    n=p+1
    F=[(p,i,(i+1)%p) for i in range(p)]
    P=set()
    for a,b,g,mask,perm in gap:
        assert len(rim)==a
        new=tuple(range(n,n+b))
        lab=rim+new
        P.update(len(F)+i for i in bits(mask))
        F.extend(tuple(lab[i] for i in face) for face in geometry(a,b)[g])
        rim=tuple(new[i] for i in dih(b)[perm])
        n+=b
    def separator_count(N,order):
        pos={v:i for i,v in enumerate(order)}
        last={v:max([pos[v]]+[pos[u] for u in N[v]]) for v in order}
        T={():1}
        active=[]
        for j,v in enumerate(order):
            old=[k for k,u in enumerate(active) if u in N[v]]
            bag=active+[v]
            forget=[i for i,u in enumerate(bag) if last[u]==j]
            keep=[i for i,u in enumerate(bag) if last[u]>j]
            U={}
            for row,count in T.items():
                for c in C:
                    w=list(row)+[(c,0)]
                    for i in old:
                        d,z=w[i]
                        w[i]=(d,z|1<<c)
                        w[-1]=(c,w[-1][1]|1<<d)
                    if any(w[i][1].bit_count()<min(3,len(N[bag[i]])) for i in forget): continue
                    key=tuple(w[i] for i in keep)
                    U[key]=U.get(key,0)+count
            T=U
            active=[bag[i] for i in keep]
        return T.get((),0)

    satcount=0
    for mask in range(1<<p):
        marked=sorted(P|set(bits(mask)))
        N=[set() for _ in range(n+len(marked))]
        for tri in F:
            for a,b in combinations(tri,2): N[a].add(b);N[b].add(a)
        for j,i in enumerate(marked,n):
            for v in F[i]: N[j].add(v);N[v].add(j)
        X=[tuple(range(4*v+1,4*v+5)) for v in range(len(N))]
        clauses=list(X)
        for v,row in enumerate(N):
            assert len(row)>=3
            for c,d in combinations(C,2):
                clauses.append((-X[v][c],-X[v][d]))
                clauses.append([X[u][j] for u in row for j in (c,d)])
        with Minisat22(bootstrap_with=clauses) as sol:
            if sol.solve():
                m=sol.get_model()
                col=[next(j for j,z in enumerate(xs) if m[z-1]>0) for xs in X]
                assert all(len({col[u] for u in row})>=min(3,len(row)) for row in N)
                satcount+=1
            else:
                import networkx as nx
                G=nx.Graph()
                G.add_edges_from((v,u) for v,row in enumerate(N[:n]) for u in row if u<n)
                ok,rot=nx.check_planarity(G)
                assert ok
                print("candidate disk rotation",rot.get_data(),"rim",rim,
                      "marked faces",[F[i] for i in marked],flush=True)
                order=[]
                for v in range(n):
                    order.append(v)
                    order.extend(n+j for j,i in enumerate(marked) if max(F[i])==v)
                print("independent exact separator count",separator_count(N,order),flush=True)
                break
    print("restricted-gap exact retest: base vertices, faces, initial masks, verified colorings",
          n,len(F),1<<p,satcount)
print("seconds",round(monotonic()-t0,2))
```
