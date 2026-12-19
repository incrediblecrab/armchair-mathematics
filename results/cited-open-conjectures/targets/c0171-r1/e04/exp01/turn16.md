```python
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
import numpy as np
import networkx as nx

# Retain R<r itself in the simultaneous level test for the residual
# witness configuration. For a cut of b edges let A be its bipartite
# incidence matrix (rows/columns are vertices of the adjacent levels).
# With degree volumes V,W and cut probabilities p=b/V and q=b/W,
#   sum_{cut} sqrt(d_u d_v) <= ||A|| sqrt(V W).
# Cauchy twice gives R_cut >= (b/||A||)sqrt(pq) and
# T_cut >= 2(b/||A||^2)pq, where T=sum_edges 2/(d_u d_v).
# Always ||A||<=sqrt(b). On an interior cut, 2-connectivity of the
# block forces a matching of size two: otherwise deleting the common
# endpoint separates the root and a vertex beyond both cut levels.
# Thus for b=2 the norm is 1; for b=3 it is at most that of P4,
# (1+sqrt(5))/2 < 13/8. No matching assumption on either end cut.
assert 5*4**2 < 9**2  # sqrt(5)<9/4

# Within a level let c be its edge count and z=2c/V. Its adjacency
# spectral radius lambda obeys lambda*(lambda+1)<=2c (remove
# isolates and apply the paper's Hong bound on each component).
# Cauchy gives R_level >= c*z/lambda >= z*(1+sqrt(1+8c))/4.
# Even with c=0 the formula is valid since z=0.

def audit(G,level):
    h=1+max(level.values())
    V=[0]*h
    counts=[0]*h
    cuts=[[] for _ in range(h-1)]
    for u in G:
        V[level[u]]+=G.degree[u]
    for u,v in G.edges():
        i,j=level[u],level[v]
        if i==j:
            counts[i]+=1
        else:
            assert abs(j-i)==1
            cuts[min(i,j)].append((u,v))
    from sympy import sqrt, simplify
    for i,S in enumerate(cuts):
        b=len(S)
        norm2=Q(b)
        if 0<i<h-2 and b in (2,3):
            assert not set.intersection(*(set(e) for e in S))
            norm2=Q(1) if b==2 else Q(169,64)
        actual=sum(1/sqrt(G.degree[u]*G.degree[v]) for u,v in S)
        bound=b*b/sqrt(norm2*V[i]*V[i+1])
        assert simplify(actual-bound).is_nonnegative
        tr=sum(Q(2,G.degree[u]*G.degree[v]) for u,v in S)
        assert tr>=Q(2*b**3,V[i]*V[i+1])/norm2
    for i,c in enumerate(counts):
        actual=sum(1/sqrt(G.degree[u]*G.degree[v]) for u,v in G.edges()
                   if level[u]==level[v]==i)
        assert simplify(actual-Q(2*c,V[i])*(1+sqrt(1+8*c))/4).is_nonnegative
    return h,len(cuts)

for B in (nx.cycle_graph(20),nx.circular_ladder_graph(12),nx.grid_2d_graph(4,8)):
    G=B.copy()
    root=next(iter(B))
    level=nx.single_source_shortest_path_length(B,root)
    for i,u in enumerate(B):
        if i%4==0:
            leaf=("leaf",u)
            G.add_edge(u,leaf)
            level[leaf]=level[u]
    r=nx.radius(G)
    print("New local R and T bounds audited:",audit(G,{v:min(i,r-1) for v,i in level.items()}))

F,Z=120,24
S=F+1
INF=10**14
U=np.arange(S,dtype=np.int64)
prod=U[:,None]*U[None,:]
rootprod=np.array([isqrt(i) for i in range(F*F+1)],dtype=np.int64)[prod]
def roots(a):
    flat=a.ravel()
    return np.fromiter((isqrt(int(x)) for x in flat),dtype=np.int64,count=flat.size).reshape(a.shape)

def relax(M):
    lows,highs=[],[]
    x=2
    while x<2*M*M:
        y=min(2*M*M-1,x+x//6)
        lows.append(x)
        highs.append(y)
        x=y+1
    L=np.array(lows,dtype=np.int64)
    H=np.array(highs,dtype=np.int64)
    nb=len(L)
    idx=np.arange(nb)
    j=np.arange(Z,dtype=np.int64)
    z=F*j//Z
    a=L[:,None,None]
    b=L[None,:,None]
    left=F*(Z-j-1)*a//(Z*(a+H[None,:,None]))
    right=F*(Z-j-1)*b//(Z*(b+H[:,None,None]))
    state=(idx[None,:,None]*S+right).ravel()
    endp=F*(Z-j-1)//Z
    start=(idx[:,None]*S+endp).ravel()
    def bounds(total,minvol):
        c=(total*j+2*(Z-j)-1)//(2*(Z-j))
        vol=np.maximum(minvol,total+2*c)
        # Both cost arrays in units of F^2; integer downward rounding.
        R=z*(F+roots(F*F*(1+8*c)))//4
        return vol,R
    vol,R=bounds(a+b,4)
    endvol,endR=bounds(L[:,None],2)
    Tr=np.broadcast_to(2*prod,(nb,S,S)).copy()
    Rc=roots(F*F*L)[:,None,None]*rootprod
    Trmid=Tr.copy()
    Rmid=Rc.copy()
    for i,small in enumerate(lows):
        if small==2:
            assert highs[i]==2
            Trmid[i]=4*prod
            Rmid[i]=2*F*rootprod
        if small==3:
            assert highs[i]==3
            Trmid[i]=2*192*prod//169
            Rmid[i]=(24*F//13)*rootprod
    live=set(range(3,M+1))
    first={}
    for t,w in ((1,0),(2,0),(4,0),(8,0),(16,0),(1,3),(2,3),(4,3),
                (8,6),(16,6),(32,6),(0,3)):
        cut=Tr+t*Rc
        mid=Trmid+t*Rmid
        row=z*z+t*R+w*vol
        end=z*z+t*endR+w*endvol
        dp=np.full(nb*S,INF,dtype=np.int64)
        np.minimum.at(dp,start,end.ravel())
        for height in range(2,M+1):
            data=dp.reshape(nb,S,1)
            close=(data+cut).min(axis=1)
            lower=int((close[:,endp]+end).min())
            upper=F*F*(21+4*t*height)//4+4*w*height*height
            if height>=3 and lower>=upper:
                live.discard(height)
                first.setdefault(height,(t,w,lower,upper))
            if height<M:
                if height>2:
                    close=(data+mid).min(axis=1)
                vals=(close[idx[:,None,None],left]+row).ravel()
                dp.fill(INF)
                np.minimum.at(dp,state,vals)
    print("Prior radius bound",M,"remaining radii",sorted(live),
          "first exclusion above surviving maximum",first.get(max(live,default=2)+1),
          flush=True)
    return live

M=25
live=set(range(3,M+1))
while M>=3:
    live &= relax(M)
    new=max(live,default=2)
    if new==M:
        break
    M=new
print("Necessary bounds only: r <=",M,"n <=",M*M,"m <=",2*M*M-1)
```
