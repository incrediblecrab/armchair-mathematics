```python
import itertools, math, time
from collections import Counter, deque
from fractions import Fraction
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import shortest_path

R={(0,1),(1,2),(2,3),(0,3)}
C={
"I":[(0,8),(0,11),(1,6),(1,7),(1,11),(2,4),(2,7),(3,4),(3,8),(3,9),(4,5),(4,7),(4,9),(5,6),(5,7),(5,9),(5,10),(6,7),(6,10),(6,11),(8,9),(8,10),(8,11),(9,10),(10,11)],
"C":[(0,4),(0,5),(1,4),(1,7),(2,6),(2,7),(3,5),(3,6),(4,8),(4,9),(5,9),(5,11),(6,10),(6,11),(7,8),(7,10),(8,9),(8,10),(9,11),(10,11)]}
masks=np.array([i for i in range(4096) if all(not ((i>>a)&(i>>b)&1) for a,b in R)])
assert len(masks)==1792
V=np.array([(masks>>i)&1 for i in range(12)])
E={(u,v):V[u]*V[v] for u,v in itertools.combinations(range(12),2)}
F=np.vstack([np.ones(len(masks),int),V,E[0,2]-E[1,3]])

# Test ALL connected cut-saturated unit skeletons. Relative to the cut,
# the matching routes are unit on crossing edges and even on the rest.
# The same-side even route t=2s is at most the unit-graph distance L_e:
# otherwise the complementary odd route and the unit path violate odd girth.
tasks=[]; eligible=Counter()
for n,es in C.items():
    sk=nx.Graph(); sk.add_edges_from(sorted(R)+es)
    for u in sk: sk.nodes[u]["rim"]=u<4
    gm=nx.algorithms.isomorphism.GraphMatcher(sk,sk,node_match=lambda a,b:a==b)
    autos=list(gm.isomorphisms_iter()); seen=set()
    for h in range(256):
        mask=5+(h<<4)
        if mask in seen: continue
        orb=set()
        for p in autos:
            v=sum(1<<p[u] for u in sk if mask>>u&1)
            orb.add(v if v&1 else v^4095)
        seen |= orb
        U={e for e in sk.edges if ((mask>>e[0])^(mask>>e[1]))&1}
        U={tuple(sorted(e)) for e in U}
        H=nx.Graph(); H.add_nodes_from(range(12)); H.add_edges_from(U)
        if not nx.is_connected(H): continue
        other=sorted(set(es)-U)
        bound=[nx.shortest_path_length(H,a,b)//2 for a,b in other]
        L=2*max(bound)
        # At g0>=3L/2, cycles with >=3 mismatching routes are automatically
        # long enough. A cycle with one mismatch has length g plus a constant.
        K=max(1,(3*L-3)//4)
        tasks.append((K,n,mask,len(orb),U,other,bound))
        eligible[n]+=len(orb)
print("eligible labelled connected cut skeletons:",eligible,
      "orbits by terminal k:",Counter((t[1],t[0]) for t in tasks),flush=True)

def actual(U,other,s,k):
    g=2*k+3; G=nx.Graph(); fresh=20
    routes={e:([1] if e in R else [1,g-1]) for e in U}
    routes.update({e:[2*a,g-2*a] for e,a in zip(other,s)})
    for side in (0,1):
        def f(v): return v if not side else (v+1)%4 if v<4 else v+8
        for e,ls in routes.items():
            if side and e in R: continue
            for w in ls:
                assert w>0
                p=[f(e[0]),*range(fresh,fresh+w-1),f(e[1])]; fresh+=w-1
                nx.add_path(G,p)
    assert nx.check_planarity(G)[0] and nx.number_of_selfloops(G)==0
    best=math.inf
    for root in range(20):
        q=deque([2*root]); dist={2*root:0}
        while q:
            i=q.popleft(); nd=dist[i]+1
            if nd>=best: break
            for u in G[i//2]:
                j=2*u+1-(i&1)
                if j==2*root+1: best=nd; break
                if j not in dist: dist[j]=nd; q.append(j)
    return len(G),G.number_of_edges(),best

examples={}; groups=Counter(); nodes=Counter(); last=None; bad=None
start=time.monotonic()
class Budget(Exception): pass
class Hit(Exception): pass
try:
    for K,n,mask,mult,U,other,bound in sorted(tasks,key=lambda t:t[:3]):
        if last!=(K,n):
            print("starting",K,n,"completed labelled skeleton counts",dict(groups),flush=True)
            last=(K,n)
        keep=np.ones(len(masks),bool)
        for e in U: keep &= E[e]==0
        mm=masks[keep]; f=F[:,keep]; ff=csr_matrix(f)
        ei=np.array([E[e][keep] for e in other])
        known=[]
        for k in range(1,K+1):
            g=2*k+3
            # Verify odd girth on actual expanded doubles at each finite base.
            nn,ne,og=actual(U,other,[1]*len(other),k)
            assert og==g
            def rec(lo,hi):
                if time.monotonic()-start>242: raise Budget
                nodes["boxes visited"]+=1
                # Shortest paths for upper bounds on both route lengths:
                # they give safe necessary conditions throughout this box.
                d=np.full((24,24),np.inf); np.fill_diagonal(d,0)
                def put(e,w):
                    for p in (0,1):
                        i,j=2*e[0]+p,2*e[1]+(p^(w&1))
                        d[i,j]=d[j,i]=min(w,d[i,j])
                for e in U:
                    put(e,1)
                    if e not in R: put(e,g-1)
                for e,a,b in zip(other,lo,hi): put(e,2*b); put(e,g-2*a)
                d=shortest_path(d,directed=False,method="FW")
                if np.any(d[np.arange(0,24,2),np.arange(1,24,2)]<g): return
                for i,(u,v) in enumerate(other):
                    hi[i]=min(hi[i],int(d[2*u,2*v])//2)
                    lo[i]=max(lo[i],(g-int(d[2*u,2*v+1]))//2)
                    if hi[i]<lo[i]: return
                if any(np.all(a<=lo) and np.all(hi<=b) for a,b in known):
                    nodes["covered by cut lift"]+=1; return
                delta=hi-lo
                if max(delta)<=1:
                    # Common exact primal witnesses for the whole integer box.
                    h=np.vstack([-ei[lo<k],ei[hi>1]])
                    b=np.r_[lo[lo<k]-k,k+1-hi[hi>1]]
                    hh=csr_matrix(h); cert=[]
                    for target in (-1,1):
                        rhs=np.array([2*k+1]+[k]*12+[target])
                        r=linprog(np.zeros(len(mm)),A_eq=ff,b_eq=rhs,A_ub=hh,b_ub=b,method="highs-ds")
                        if r.status==2: break
                        assert r.success,r.message
                        ix=np.flatnonzero(r.x>1e-9)
                        z=[Fraction(float(v)).limit_denominator(10**7) for v in r.x[ix]]
                        den=math.lcm(*(v.denominator for v in z))
                        w=np.array([int(v*den) for v in z],dtype=object)
                        assert min(w)>0 and np.array_equal(f[:,ix]@w,rhs.astype(object)*den)
                        assert np.all(h[:,ix]@w<=b.astype(object)*den)
                        cert.append((den,list(zip(map(int,mm[ix]),map(int,w)))))
                    if len(cert)==2:
                        known.append((lo.copy(),hi.copy()))
                        nodes["exact two-endpoint boxes"]+=1
                        if k==2 and max(delta):
                            score=(all(den==1 for den,_ in cert),int(sum(delta)),-sum(len(v) for _,v in cert))
                            if n not in examples or score>examples[n][0]:
                                examples[n]=(score,mask,list(zip(other,lo.tolist(),hi.tolist())),cert,(nn,ne,og))
                        return
                j=int(np.argmax(delta))
                if delta[j]==0:
                    bad=(n,k,mask,list(zip(other,lo.tolist())),actual(U,other,lo,k))
                    raise Hit
                mid=(int(lo[j])+int(hi[j]))//2
                left=hi.copy(); left[j]=mid; right=lo.copy(); right[j]=mid+1
                rec(lo.copy(),left); rec(right,hi.copy())
            rec(np.ones(len(other),int),np.minimum(k+1,bound))
        # For k>K, reduce to K keeping each s fixed. Odd girth survives:
        # a mismatching route has reduced length >=g0-L (including crossing
        # edges' g0-1 routes). Every odd cycle has an odd number of mismatches.
        # Lift the endpoint colorings by adding both shores as fresh colors
        # per increment of k. Same-shore k-z and rim D stay unchanged.
        groups[n,K]+=mult
except Budget:
    print("time budget at",n,K,mask,k,flush=True)
except Hit:
    print("NONMAXIMAL interval, not necessarily separated:",bad,flush=True)
print("all-k certified labelled skeletons by terminal k:",dict(groups),"work:",dict(nodes))
for n,ex in examples.items(): print("explicit k=2 boxes; cut mask, bounds, (-1,+1) certificates, double n,m,og",n,ex)
```
