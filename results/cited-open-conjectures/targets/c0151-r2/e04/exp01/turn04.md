```python
import itertools, math
from collections import Counter
from fractions import Fraction
import numpy as np
import networkx as nx

# Polarize the shared-Gram inequality into an integer kernel on six vertices.
# With B=6G, its sign on a weighted graph is the sign of
# E[A_ab A_cd (16-(6 A_xy+B_ab(x,y))(6 A_xy+B_cd(x,y)))].
u = np.array([0,1,-1,0])
z = np.array([1,1,1,-2])
B = 3*np.outer(u,u)+np.outer(z,z)
perm = np.array(list(itertools.permutations(range(6))))
a,b,c,d,x,y = perm.T

def mask(A):
    return sum(int(A[i,j])<<h for h,(i,j) in enumerate(itertools.combinations(range(len(A)),2)))

def kernel(A):
    def term(a,b):
        return 6*A[x,y]+B[2*A[a,x]+A[b,x],2*A[a,y]+A[b,y]]
    return int(np.sum(A[a,b]*A[c,d]*(16-term(a,b)*term(c,d))))

graphs = []
for G in nx.graph_atlas_g():
    if not 1<=len(G)<=7 or any(len(cl)>=4 for cl in nx.find_cliques(G)):
        continue
    graphs.append(nx.to_numpy_array(G,dtype=np.int64))
rows = sorted((kernel(A),mask(A),int(A.sum()//2)) for A in graphs if len(A)==6)
print("polarization on unlabeled K4-free graphs of order 6: (negative,zero,positive)",
      tuple(sum(np.sign(v)==s for v,_,_ in rows) for s in (-1,0,1)))
print("negative (720*symmetrized kernel, lex-pair mask, edges)",
      [(v,hex(M),m) for v,M,m in rows if v<0])

# Exact vectorized evaluation on positive weights in {1,2,3}, using batching.
# Include singular weight limits with just one or two macroscopic bags via {1,8}.
# n<=56, m<=1045 here; all intermediate 64-bit quantities have ample headroom.
def weighted(A,w):
    i,j = np.triu(A,1).nonzero()
    q = 2*A[i]+A[j]
    table = B[q[:,:,None],q[:,None,:]].reshape(len(i),len(A)**2)
    ew = w[:,i]*w[:,j]
    n,m = w.sum(1),ew.sum(1)
    good = 18*m>4*n*n
    w,n,m,ew = w[good],n[good],m[good],ew[good]
    Y = (ew@table).reshape(-1,len(A),len(A))
    X = 6*m[:,None,None]*A+Y
    sq = np.einsum("bi,bij,bj->b",w,X**2,w)
    target = 16*(n*m)**2
    return w,n,m,sq,target

best, counts = {}, Counter()
templates = Counter()
for A in graphs:
    k = len(A)
    if not A.any():
        continue
    bad = False
    for alphabet in ((1,2,3),(1,8)):
        W = np.array(list(itertools.product(alphabet,repeat=k)),dtype=np.int64)
        if alphabet==(1,8):
            W=W[(W==8).any(1)]
        for start in range(0,len(W),512):
            w,n,m,sq,target=weighted(A,W[start:start+512])
            counts["dense"] += len(w)
            counts["fail"] += int(np.sum(sq>target))
            counts["equal"] += int(np.sum(sq==target))
            if not len(w):
                continue
            bad |= bool(np.any(sq>target))
            # Floating selection is not needed: retain each batch's true extremum.
            h = max(range(len(w)),key=lambda t:Fraction(int(sq[t]),int(target[t])))
            R = Fraction(int(sq[h]),int(target[h]))
            if k not in best or R>best[k][0]:
                best[k]=(R,hex(mask(A)),w[h].tolist(),int(n[h]),int(m[h]))
    templates["tested"]+=1
    templates["some failure"]+=int(bad)
print("exact integer weighted tests:",dict(counts),dict(templates))
for k,v in sorted(best.items()):
    print("order",k,"largest exact ratio, mask, weights, n, m:",v)
```
