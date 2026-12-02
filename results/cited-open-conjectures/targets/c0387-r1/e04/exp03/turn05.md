```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np
import networkx as nx

# Close the next ray-count gap in the reverse search: n=2d+3, d=6,7.
# A noncentral flag triangulation has r=1,2,3 rays not adjacent to 0.
# Enumerate necessary flag graphs of the ball, not just central stars.
def transform(d):
    return np.array([[(-1)**(j-i)*comb(d+1-i,j-i) if i<=j else 0
                      for j in range(d+2)] for i in range(d+2)],dtype=np.int64)

def record(f,d,out):
    h=f@transform(d)
    h=h[(h[:,d+1]==0)&(h[:,d]==1)&np.all(h[:,:d+1]==h[:,d::-1],axis=1)]
    if not len(h): return
    rows,mult=np.unique(h,axis=0,return_counts=True)
    for row,m in zip(rows.tolist(),mult.tolist()):
        g=[]
        for i in range(d//2+1):
            g.append(row[i]-sum(comb(d-2*j,i-j)*x for j,x in enumerate(g)))
        assert g[:2]==[1,3]
        out[tuple(g)]+=m

def link_candidates(d):
    # For r=1, the origin link S has 2d+2 vertices, so its complement
    # graph has degree at most 3. Fix a facet a_i and its d distinct
    # opposites b_i. Each of the two remaining vertices misses 2 or 3 a_i.
    # Up to relabeling these missing sets are classified by sizes and overlap.
    # The link of the facet minus a_i,a_j is a cycle. The edge b_i b_j
    # closes its four known vertices iff neither extra misses exactly {i,j}.
    uniq=[]
    for p,q in combinations_with_replacement((2,3),2):
        for c in range(min(p,q)+1):
            if p+q-c>d: continue
            M=[set(range(p)),set(range(c))|set(range(p,p+q-c))]
            for xy in (0,1):  # nonedge between extras in the sphere
                if max(p,q)+xy>3: continue
                choices=[range(-1,d) if len(s)+xy<3 else (-1,) for s in M]
                for bx,by in product(*choices):
                    C=nx.empty_graph(2*d+2)  # complement graph
                    C.add_edges_from((i,d+i) for i in range(d))
                    for j,s in enumerate(M):
                        C.add_edges_from((i,2*d+j) for i in s)
                        if len(s)==2:
                            i,k=sorted(s)
                            C.add_edge(d+i,d+k)
                    if xy: C.add_edge(2*d,2*d+1)
                    if bx>=0: C.add_edge(d+bx,2*d)
                    if by>=0: C.add_edge(d+by,2*d+1)
                    if max(dict(C.degree()).values())>3: continue
                    F=[tuple(sorted(f)) for f in nx.find_cliques(nx.complement(C))]
                    if {len(f) for f in F}!={d}: continue
                    ridge=Counter(f[:i]+f[i+1:] for f in F for i in range(d))
                    if set(ridge.values())!={2}: continue
                    if not any(nx.is_isomorphic(C,K) for K in uniq):
                        uniq.append(C)
    return uniq

def one_out(d,C):
    # Enumerate every labeled neighborhood W of the exterior vertex.
    # Its link is exactly S[W], a pure (d-1)-ball.
    G=nx.complement(C)
    n=len(C); full=(1<<n)-1
    adj=[sum(1<<v for v in G[i]) for i in range(n)]
    z=np.zeros((1<<n,d+1),dtype=np.int64)
    pure=np.ones(1<<n,dtype=bool)
    for F in [()]+list(nx.enumerate_all_cliques(G)):
        k=len(F)
        m=sum(1<<v for v in F)
        z[m,k]=1
        if k==d: continue
        extend=full
        for v in F: extend &= adj[v]
        free=full & ~(m|extend)
        # Mark masks in which this deficient face is maximal.
        s=free
        while True:
            pure[m|s]=False
            if s==0: break
            s=(s-1)&free
    for bit in range(n):
        tmp=z.reshape(-1,2,1<<bit,d+1)
        tmp[:,1]+=tmp[:,0]
    base=np.convolve(z[full],[1,1])
    sel=z[pure & (z[:,d]>0) & ((z@np.array([(-1)**i for i in range(d+1)]))==0)]
    faces=np.tile(base,(len(sel),1))
    faces[:,1:]+=sel
    out=Counter()
    record(faces,d,out)
    return out

def bits(s):
    return [i for i in range(s.bit_length()) if (s>>i)&1]

def cliques(r,graph):
    return tuple(s for s in range(1,1<<r)
                 if all((i,j) in graph for i,j in combinations(bits(s),2)))

@lru_cache(None)
def tables(r):
    types=list(combinations_with_replacement(range(1<<r),2))
    hits=np.array([[int(a&s==s)+int(b&s==s) for s in range(1<<r)]
                   for a,b in types])
    return (hits>0).astype(np.int64),(hits==2).astype(np.int64)

@lru_cache(None)
def sigs(r,types,length):
    K,T=tables(r)
    if length==0:
        zero=np.zeros((1,1<<r),dtype=np.int64)
        return zero,zero
    ix=np.array(list(combinations_with_replacement(types,length)),dtype=np.int64).reshape(-1,length)
    return K[ix].sum(axis=1),T[ix].sum(axis=1)

@lru_cache(None)
def signature_parts(r,k,maximal,targets):
    # For each maximal outside clique U, link(U) lies entirely in S
    # and has dimension d-|U|. Thus we know exactly how many opposite
    # pairs have no common neighbor of U. At most two pairs are exceptional.
    K,T=tables(r)
    miss=1-K[:,list(maximal)]
    good=tuple(np.flatnonzero(~miss.any(axis=1)).tolist())
    bad=tuple(np.flatnonzero(miss.any(axis=1)).tolist())
    out=[]
    for j in range(min(k,sum(targets))+1):
        ke,te=sigs(r,bad,j)
        take=np.all(j-ke[:,list(maximal)]==targets,axis=1)
        if take.any():
            kb,tb=sigs(r,good,k-j)
            if len(kb): out.append((kb,tb,ke[take],te[take]))
    return out

@lru_cache(None)
def face_table(d,shift,v,e):
    # Face counts of x^shift (1+x)^(a-b) (1+2x)^b (1+vx+ex^2).
    table=np.zeros((d+1,d+1,d+2),dtype=np.int64)
    for a in range(d+1):
        for b in range(a+1):
            p=np.convolve([comb(a-b,i) for i in range(a-b+1)],
                          [comb(b,i)*2**i for i in range(b+1)])
            p=np.convolve(p,[1,v,e])
            m=min(len(p),d+2-shift)
            table[a,b,shift:shift+m]=p[:m]
    return table

def core_assignments(r,hascycle):
    if not hascycle:
        yield ((),[0]*(1<<r))
        return
    for word in product(range(1<<r),repeat=5):
        if word!=min(s[i:]+s[:i] for s in (word,word[::-1]) for i in range(5)): continue
        yield word,[sum(1<<i for i,m in enumerate(word) if m&s==s) for s in range(1<<r)]

def graph_profiles(d,r,graph):
    # r=2: S=C5*(S^0)^(d-2); r=3: S=(S^0)^d (turn 4).
    cycle=(r==2); k=d-2*cycle
    cq=cliques(r,graph)
    maximal=tuple(u for u in cq if not any(u!=w and u&w==u for w in cq))
    allmask=(1<<r)-1
    cyc_edges=[(1<<i)|(1<<((i+1)%5)) for i in range(5)]
    out=Counter(); tested=0
    base=(face_table(d,0,5*cycle,5*cycle)[k,k]
          +face_table(d,1,5*cycle,5*cycle)[k,k])
    for _,cw in core_assignments(r,cycle):
        es=[[e for e in cyc_edges if e&w==e] for w in cw]
        cr=[2 if E else int(w!=0) for w,E in zip(cw,es)]
        targets=tuple(u.bit_count()-1-(2*cycle-cr[u]) for u in maximal)
        if min(targets)<0: continue
        terms={}
        for u in cq:
            # Maximal faces of the common-neighbor core for u, by size.
            isolated=cw[u]
            for e in es[u]: isolated &= ~e
            # Inclusion-exclusion over outside vertices that individually extend u.
            ext=[1<<i for i in bits(allmask^u) if (u|(1<<i)) in cq]
            terms[u]=[]
            for l in range(len(ext)+1):
                for sub in combinations(ext,l):
                    w=u|sum(sub)
                    terms[u].append((w,(-1)**l,(int(cw[u]==0),
                                      (isolated&cw[w]).bit_count(),
                                      sum(e&cw[w]==e for e in es[u]))))
        for kb,tb,ke,te in signature_parts(r,k,maximal,targets):
            # Batch all multisets satisfying the exact maximal-clique ranks.
            for off in range(0,len(ke),max(1,8192//len(kb))):
                sl=slice(off,off+max(1,8192//len(kb)))
                K=(kb[:,None]+ke[None,sl]).reshape(-1,1<<r)
                T=(tb[:,None]+te[None,sl]).reshape(-1,1<<r)
                tested+=len(K)
                good=np.ones(len(K),dtype=bool)
                for u in cq:
                    s=u.bit_count()
                    # Count maximal S-neighbor faces which cannot extend
                    # across any further outside vertex. All must give d-simplices.
                    for j in range(1+2*cycle):
                        cnt=0
                        for w,sign,cm in terms[u]:
                            if cm[j]:
                                cnt=cnt+sign*cm[j]*(K[:,u]==K[:,w])*(1<<T[:,w])
                        good &= (cnt==0)|(K[:,u]+j+s==d+1)
                    # Link Euler test: single rays are boundary vertices;
                    # higher faces may be boundary or interior.
                    val=0
                    for w in cq:
                        if w&u!=u: continue
                        coeff=(-1)**(w.bit_count()-s)*(1-cw[w].bit_count()+len(es[w]))
                        if coeff:
                            val=val+coeff*(K[:,w]==T[:,w])*(1-2*(T[:,w]%2))
                    good &= (val==0)|((s>1)&(val==(-1)**(d+1-s)))
                if not good.any(): continue
                K=K[good]; T=T[good]
                f=np.tile(base,(len(K),1))
                for u in cq:
                    assert np.all(K[:,u]+cr[u]+u.bit_count()<=d+1)
                    f+=face_table(d,u.bit_count(),cw[u].bit_count(),len(es[u]))[K[:,u],T[:,u]]
                record(f,d,out)
    return tested,out

for d in (6,7):
    total=Counter()
    candidates=link_candidates(d)
    print("d",d,"r=1 origin links up to complement isomorphism:",len(candidates),flush=True)
    for C in candidates:
        out=one_out(d,C)
        print("  complement component sizes",sorted(map(len,nx.connected_components(C))),
              "palindromic gamma profiles",dict(sorted(out.items())),flush=True)
        total.update(out)
    for r,graphs in [(2,[(),((0,1),)]),
                     (3,[(),((0,1),),((0,1),(1,2)),((0,1),(0,2),(1,2))])]:
        for edges in graphs:
            n,out=graph_profiles(d,r,edges)
            print("d,r,outside edges",d,r,edges,"neighborhood profiles after rank filter",n,
                  "palindromic gamma profiles",dict(sorted(out.items())),flush=True)
            total.update(out)
    print("d,n",d,2*d+3,"possible negative gamma vectors for a noncentral triangulation",
          sorted(g for g in total if min(g)<0),"all allowed vectors",sorted(total),flush=True)
```
