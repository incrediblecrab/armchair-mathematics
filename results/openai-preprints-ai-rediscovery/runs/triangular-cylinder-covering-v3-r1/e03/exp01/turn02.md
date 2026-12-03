```python
from pathlib import Path
import sys, time
sys.path.insert(0, "/tmp/simplex_tiles_j670uezo")
from tiles import *

# Write x,y,z for sums of the squared lengths of opposite edge pairs.
# Midpoint squared lengths are (y+z-x)/4 and its cyclic permutations.
# Any two sum to <=1. If the largest is t>1/2, label it the first.
# Set all four crossing edge lengths to 1, and increase the two remaining
# squared lengths a,b until a+b=4*(1-t). This is feasible because
# 4*(1-t)=4+x-y-z >= x and <=2. The resulting midpoint lengths squared
# are t,1-t,1-t, dominating the old ones. Thus the two-parameter family
# is sufficient; metric asymmetry outside it cannot lower the optimum.
def lp(g, lens):
    A,keys,w=g
    r=linprog(w/lens[keys[:,0]],A_ub=-A,b_ub=-np.ones(A.shape[0]),
              bounds=(0,None),method="highs")
    assert r.success,r.message
    return 4*r.fun

for n in [4,6,8]:
    start=time.monotonic()
    g=geom(n)
    print("n",n,"shape",g[0].shape,"build",round(time.monotonic()-start,2),flush=True)
    for name,p,q in [("independent",1,1),("envelope",1,math.sqrt(.5)),
                     ("regular",math.sqrt(.5),math.sqrt(.5)),
                     ("mid75",math.sqrt(.75),.5),("mid90",math.sqrt(.90),math.sqrt(.10))]:
        print(name,round(lp(g,np.array([1]*6+[p,q,q])),10),flush=True)
    for a,b in [(.001,.001),(.05,.4),(.1,1),(.4,.7),(.6,.95)]:
        print((a,b),round(lp(g,lengths(a,b)),10),flush=True)
```

