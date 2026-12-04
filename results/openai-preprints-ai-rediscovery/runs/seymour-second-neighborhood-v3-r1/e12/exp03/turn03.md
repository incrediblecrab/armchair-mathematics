```python
from itertools import product
from functools import reduce
import numpy as np

# Masks in forward coordinates: (a,b) means forward offsets a and reverse offsets -b.
states = [(a,b) for a,b in product(range(64), repeat=2) if not a & b]
index = {z:i for i,z in enumerate(states)}
a,b = np.array(states,dtype=np.uint8).T
neg = np.array([sum(1 << (-j%6) for j in range(6) if x>>j&1)
                for x in range(64)], dtype=np.uint8)
add = np.array([[reduce(int.__or__, (1 << ((i+j)%6) for i in range(6)
                 for j in range(6) if x>>i&1 and y>>j&1),0)
                 for y in range(64)] for x in range(64)], dtype=np.uint8)
pop = np.array([x.bit_count() for x in range(64)],dtype=np.int16)
A = [[36,0,57,2],[63,4,0,0],[48,0,36,63],[31,0,0,32]]
A[1][2],A[2][1] = a[:,None],neg[b[:,None]]
A[1][3],A[3][1] = a[None,:],neg[b[None,:]]
n = len(states)
Q = np.empty((n,n,4,4),dtype=np.int16)
for i,j in product(range(4),repeat=2):
    t = A[i][j]
    for k in range(4):
        t = t | add[A[i][k],A[k][j]]
    Q[:,:,i,j] = 2*pop[A[i][j]]-pop[t]

# Key proposed transfer independent of knowing a source dual:
# always fill ALL holes of pair (1,2) in direction 1->2.
# With m new offsets, take P=I, Z=I+m e1 e0^T.
# Row 1 gains 2m in column 2. New returns to 1 have at most m |A21|
# offsets, whereas Q01 <= -|A21| from any fixed offset in A02.
# All other rows already saturate column 2 (all allowed offsets).
m = 6-pop[a|b]
fc = np.array([index[(63^y,y)] for x,y in states])
T = Q[fc]
rhs = Q.copy()
rhs[:,:,1,:] += m[:,None,None]*Q[:,:,0,:]
assert np.all(T>=rhs)
others = [0,2,3]
assert np.array_equal(T[:,:,others,:],Q[:,:,others,:])
assert np.all(T[:,:,1,2]-Q[:,:,1,2]==2*m[:,None])
assert np.all(T[:,:,1,1]-Q[:,:,1,1]>=-m[:,None]*pop[b][:,None])
assert np.all(Q[:,:,0,1]<=-pop[b][:,None])
assert np.all((T[:,:,1,0]==Q[:,:,1,0]) & (T[:,:,1,3]==Q[:,:,1,3]))

# Full-support completed dual, so transport uses the modified row of Z.
s = np.array([3,0,1,1],dtype=np.int16)
d = np.array([18,1,6,6],dtype=np.int16)
assert np.all(d @ T <= 0)
w = np.broadcast_to(d,(n,4)).copy()
w[:,0] += m
assert np.all((w[:,None,None,:] @ Q)<=0)
partial = np.flatnonzero(m)
sub = np.ix_(partial,partial)
entry = (T>=Q).all(axis=(-1,-2))
print("canonical completion: all",n*n,"templates pass; both incomplete:",
      entry[sub].size,"entrywise:",int(entry[sub].sum()),
      "requiring non-entrywise comparison for this completion:",int((~entry[sub]).sum()))

# Independently verify why completed duals admit a common choice. Fixed
# 3x3 outer matrix; in column 1, each positive direct count in rows 2,3
# is bounded by the reached count from 0 using a fixed first offset.
outer = np.array([[-1,2,-4],[-2,-1,6],[4,-6,-3]],dtype=np.int16)
assert np.all(Q[:,:,others,:][:,:,:,others]==outer)
assert np.all(Q[:,:,0,1]<=-pop[b][None,:])
assert np.all(Q[:,:,2,1]<=pop[b][:,None]) and np.all(Q[:,:,3,1]<=pop[b][None,:])
assert np.all(Q[:,:,1,1]<=0)
assert np.all(d @ Q<=0)
r = s @ Q
assert np.all(r[:,:,others]<=-1) and np.all(r[:,:,1]<=0)
assert np.all((r[:,:,1]!=0) | (Q[:,:,:,1].max(axis=-1)<=0))

# Cover *every* mixed filling of either pair as well. Unlike the
# canonical sponsor above, this fallback exploits the source subcertificate s.
# If sM_j=0, that entire column is nonpositive: P may zero this column.
# Otherwise repair any deficit in row i using the minimum number c_i
# of copies of s. Z=I+c s^T, transported dual dZ=d+(d.c)s.
seen = entry_total = diag_total = mixed_total = repaired = cmax = 0
hard_example = None
full = np.flatnonzero(m==0)
for axis in range(2):
    q = Q if axis==0 else Q.swapaxes(0,1)
    for f in full:
        ix = np.flatnonzero(((a&b[f])==0)&((b&a[f])==0)&(m>0))
        M = q[np.ix_(ix,partial)]
        H = q[f,partial]
        ent = (H>=M).all(axis=(-1,-2))
        # Also count the exact diagonal-P, Z=I feasibility test from turn 2.
        invpos = np.where(H>0,60//np.maximum(H,1),0)
        lo = np.maximum(0,(M*invpos).max(axis=-2))
        diag = (H[None,:,:,:]*lo[:,:,None,:]>=60*M).all(axis=(-1,-2))
        res = s @ M
        keep = (res<0) | ent[:,:,None]
        HP = H[None,:,:,:]*keep[:,:,None,:]
        need = np.maximum(M-HP,0)
        den = np.maximum(-res,1)[:,:,None,:]
        c = ((need+den-1)//den).max(axis=-1)
        assert np.all(HP>=M+c[:,:,:,None]*res[:,:,None,:])
        assert np.all(d @ H<=0)
        back = d + (c @ d)[:,:,None]*s
        assert np.all((back[:,:,None,:] @ M)<=0)
        seen += ent.size
        entry_total += int(ent.sum())
        diag_total += int(diag.sum())
        mixed_total += int((~diag).sum())
        repaired += int((c.max(axis=-1)>0).sum())
        cmax = max(cmax,int(c.max()))
        if hard_example is None and not diag.all():
            i,j = np.argwhere(~diag)[0]
            xy = [states[ix[i]],states[partial[j]]]
            if axis: xy.reverse()
            hard_example = dict(states=xy,completed_pair=(1,axis+2),filled_state=states[f],
                M=M[i,j].tolist(),T=H[j].tolist(),Pdiag=keep[i,j].astype(int).tolist(),
                Z=(np.eye(4,dtype=int)+np.outer(c[i,j],s)).tolist(),
                d=d.tolist(),transported=back[i,j].tolist())
print("all completions:",seen,"entrywise:",entry_total,"diagonal P with Z=I:",diag_total,
      "outside diagonal test but certified:",mixed_total,"positive row correction in fallback:",
      repaired,"largest correction coefficient:",cmax)
print("exact non-diagonal example:",hard_example)
```
