```python
from math import comb
from fractions import Fraction
import numpy as np

# An individual base orbit (p full, e empty, s mixed pairs) shatters
# a probe of k coordinates containing h whole pairs iff
# h <= min(p,e,s) and max(p,e) <= m-k+h. Thus its VC dimension is:
def orbit_vc(m,p,e):
    return m-max(p,e)+min(p,e,m-p-e)

# Check the formula directly against the definition before using it to prune.
for m in range(1,5):
    families = {}
    for x in range(1 << (2*m)):
        pair = [(x >> (2*i)) & 3 for i in range(m)]
        families.setdefault((pair.count(3),pair.count(0)), []).append(x)
    for (p,e), fam in families.items():
        vc = max(S.bit_count() for S in range(1 << (2*m))
                 if len({S & x for x in fam}) == 1 << S.bit_count())
        assert vc == orbit_vc(m,p,e)
print("Single-orbit VC formula verified by explicit traces for m=1..4.", flush=True)

def run(m):
    R, end = 2*m+1, m+1
    dtype = np.int64 if m <= 32 else object
    pref = np.zeros((end+1,R), dtype=dtype)
    V = np.full((end,R), -1, dtype=np.int16)
    for r in range(R):
        for p in range(max(0,r-m),r//2+1):
            e, s = m-r+p, r-2*p
            pref[p+1,r] = comb(m,p)*comb(m-p,e)*(1 << s)
            V[p,r] = orbit_vc(m,p,e)
    pref = pref.cumsum(axis=0)
    # For any interval and rank compute the largest VC of a constituent orbit.
    mx = np.full((end+1,end+1,R), -1, dtype=np.int16)
    for lo in range(end):
        mx[lo,lo+1:] = np.maximum.accumulate(V[lo:],axis=0)
    a,c = np.triu_indices(end+1)
    intervals = [(c,end),(a,c),(0,a)]
    w = [pref[hi]-pref[lo] for lo,hi in intervals]
    v = [mx[lo,hi] for lo,hi in intervals]
    order = [0,0,1,2,2]
    def optimum(d,all_five):
        # DP over strictly increasing choices of the five ranks; every
        # (a,b=c-1) is optimized separately. -1 denotes no feasible choice.
        legal = [(vv<=d) & ((ww>0) if all_five else True)
                 for vv,ww in zip(v,w)]
        prev = np.where(legal[0],w[0],-1)
        for j in order[1:]:
            prev = np.maximum.accumulate(prev,axis=1)
            cur = np.full_like(prev,-1)
            ok = legal[j][:,1:] & (prev[:,:-1]>=0)
            cur[:,1:] = np.where(ok,prev[:,:-1]+w[j][:,1:],-1)
            prev = cur
        index = int(prev.argmax())
        row,r = divmod(index,R)
        val = int(prev[row,r])
        if val < 0:
            return val,None
        # Recover an explicit maximizing rank tuple for this row.
        paths = {i:(int(w[0][row,i]),(i,)) for i in range(R) if legal[0][row,i]}
        for j in order[1:]:
            nxt, best = {}, None
            for i in range(R):
                if best is not None and legal[j][row,i]:
                    nxt[i] = (best[0]+int(w[j][row,i]),best[1]+(i,))
                if i in paths and (best is None or paths[i]>best):
                    best = paths[i]
            paths = nxt
        assert paths[r][0] == val
        return val,(d,paths[r][1],int(a[row]),int(c[row])-1,val,comb(2*m+1,d))

    above, equal, sample, closest = 0,0,None,None
    for d in range(4,m):  # d=m is already settled by Sperner.
        bound = comb(2*m+1,d)
        N, ex = optimum(d,False)
        assert N >= bound  # the complete d-layer is available
        if N>bound:
            above += 1
            if sample is None:
                sample = ex
        else:
            equal += 1
        N5, ex5 = optimum(d,True)
        if N5 >= 0:
            q = Fraction(N5,bound)
            if closest is None or q>closest[0]:
                closest = (q,ex5)
    print("m",m,"(m,d) above/equal after individual-orbit VC filter",above,equal,
          "first above",sample,"best ratio with five nonempty ranks",
          None if closest is None else (str(closest[0]),closest[1]),flush=True)

for m in [*range(5,33),36,40,48]:
    run(m)
```
