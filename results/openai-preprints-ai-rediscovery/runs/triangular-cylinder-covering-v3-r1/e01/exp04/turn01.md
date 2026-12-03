```python
import numpy as np
from itertools import combinations
from scipy.interpolate import BSpline

# Slab covers of the standard tetrahedron. Height values at its vertices
# are (0,a,b,1). Each slab gets its own cylinder and its own axis.
# First relax the common affine map: allow each axis to attain its maximum
# length separately, subject to all six transformed edges having length <=1.
def facecdf(t, v):
    x,y,z = sorted(v)
    if x == z:
        return (t >= x).astype(float)
    f = np.zeros_like(t)
    if x < y:
        i = (x < t) & (t < y)
        f[i] = (t[i]-x)**2/((y-x)*(z-x))
    if y < z:
        i = (y <= t) & (t < z)
        f[i] = 1-(z-t[i])**2/((z-x)*(z-y))
    f[t >= z] = 1
    return f

def search(a,b,n=60):
    w = np.array([0.,a,b,1.])
    t = np.unique(np.r_[np.linspace(0,1,n+1), w])
    F = np.array([facecdf(t,np.delete(w,j)) for j in range(4)]).T
    # Account for an original horizontal face at height zero.
    F[0] = 0
    G = BSpline.basis_element(w)(t)
    G[[0,-1]] = 0
    I = np.eye(4)
    dirs = [I[i]-I[j] for i,j in combinations(range(4),2)]
    for i,j,k in combinations(range(4),3):
        v = (w[j]-w[k])*I[i]+(w[k]-w[i])*I[j]+(w[i]-w[j])*I[k]
        if np.max(abs(v)) > 1e-12:
            dirs.append(2*v/sum(abs(v)))
    A = np.array(dirs).T
    # Ratio brightness(slab)/brightness(tetrahedron), using the contributions
    # from the four old faces plus both cut faces. The rays listed above are
    # all vertices of the sign chambers for the resulting linear fractions.
    H = F @ abs(A)/2
    J = G[:,None]*abs(w @ A)/2
    d = np.zeros(len(t))
    prev = []
    for r in range(1,len(t)):
        options = d[:r,None]+H[r]-H[:r]+J[r]+J[:r]
        p,j = np.unravel_index(options.argmin(),options.shape)
        d[r] = options[p,j]
        prev.append((p,j))
    path=[]
    r=len(t)-1
    while r:
        p,j=prev[r-1]
        path.append((round(float(t[p]),5),round(float(t[r]),5),j))
        r=p
    return d[-1],path[::-1]

results=[]
for i in range(16):
    for j in range(i,16):
        a,b=i/15,j/15
        value,path=search(a,b)
        results.append((round(float(value),10),a,b,path))
print("Lowest relaxed orbit bounds, axis IDs 0..5 = edges, 6..9 = face tangents:")
for row in sorted(results)[:8]:
    print(row)
for a,b in [(0,1),(1/4,3/4),(1/3,2/3),(1/2,1/2),(0,0)]:
    print("sample",a,b,search(a,b))
```
