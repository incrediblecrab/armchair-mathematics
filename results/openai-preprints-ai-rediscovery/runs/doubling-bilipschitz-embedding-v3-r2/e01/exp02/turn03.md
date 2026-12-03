```python
import numpy as np
from scipy.sparse import csr_matrix

# Keep the horizontal coordinate, and use only R^3 transversely.
# The bend on an edge is perpendicular to its chord and to the last
# bend traversed on a sloping (middle) child. Flat children retain that memory.
def compare(depth):
    width = 4**depth
    axes = 1 + sum(6**j for j in range(depth))
    X = [np.zeros(axes, dtype=np.int64) for _ in range(2)]
    X[1][0] = width
    Y = [np.zeros(4), np.array([float(width), 0., 0., 0.])]
    edges = [(0, 1, np.zeros(3))]
    axis = 0
    for j in range(1, depth+1):
        h = 4**(depth-j)
        children = []
        for u,v,previous in edges:
            axis += 1
            s = (X[v]-X[u])//4
            w = np.zeros(axes, dtype=np.int64)
            w[axis] = h
            b = (Y[v]-Y[u])/4
            normals = np.array([b[1:]/h, previous])
            e = np.linalg.svd(normals, full_matrices=True)[2][-1]
            assert np.max(np.abs(normals @ e)) < 1e-10
            z = h*np.r_[0.,e]
            a,t,c,n = range(len(X),len(X)+4)
            X += [X[u]+s,X[u]+2*s+w,X[u]+3*s,X[u]+2*s-w]
            Y += [Y[u]+b,Y[u]+2*b+z,Y[u]+3*b,Y[u]+2*b-z]
            children += [(u,a,previous),(a,t,e),(t,c,e),
                         (a,n,e),(n,c,e),(c,v,previous)]
        edges = children
    X = csr_matrix(np.array(X))
    Y = np.array(Y)
    G = (X @ X.T).toarray()
    H = Y @ Y.T
    i,j = np.triu_indices(len(Y),1)
    Q = G[i,i]+G[j,j]-2*G[i,j]
    T = H[i,i]+H[j,j]-2*H[i,j]
    assert Q.min() > 0
    ratios = np.sqrt(T/Q)
    print("depth, points, min/max length ratio, distortion:",
          depth,len(Y),ratios.min(),ratios.max(),ratios.max()/ratios.min())

for depth in range(1,5):
    compare(depth)
```
