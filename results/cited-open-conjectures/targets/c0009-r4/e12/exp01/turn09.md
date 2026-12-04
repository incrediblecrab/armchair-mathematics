```python
from itertools import combinations, product
from collections import Counter
import numpy as np

# Test all four anchor degrees jointly. A red peeling pass has one slot
# for each active smaller (row pass) or larger (column pass) endpoint.
# If s slots in a complete schedule are empty, e_R=284-s and the total
# blue-degree deficit is 8-2s. Slots at different anchors are distinct.
N = 40
A = np.array([a for a in combinations(range(N),4)
              if a <= tuple(39-j for j in a[::-1])], dtype=np.int16)
n = len(A)
beg = np.column_stack((np.zeros(n,dtype=np.int16), A+1))
end = np.column_stack((A,np.full(n,40,dtype=np.int16)))
G = end-beg
cyc = np.column_stack((G[:,1:4],G[:,0]+G[:,4]))
flanks = [(3,0),(0,1),(1,2),(2,3),(3,0)]

def schedule(direction):
    l,r = 0,39
    for h in range(8):
        row = (h+direction)%2==0
        yield l,r,row
        if row: r -= 1
        else: l += 1

def unfillable(z, mask, direction, incident):
    # For each anchor-side, candidate seats form nested sets as the
    # schedule advances. Hall deficiency = max over suffixes of
    # (active slots in suffix - candidate seats at its first pass).
    slots = [np.zeros(n,dtype=np.int16) for _ in range(2)]
    miss = [s.copy() for s in slots]
    for l,r,row in reversed(list(schedule(direction))):
        side = int(row)
        live = ((l<=A[:,z]) & (A[:,z]<r) if row else
                (l<A[:,z]) & (A[:,z]<=r))
        slots[side] += live
        seats = np.zeros(n,dtype=np.int16)
        for g in range(5):
            if not (mask>>g&1) or (incident and z not in flanks[g]):
                continue
            if (g>z) != row:
                continue
            seats += np.maximum(0,np.minimum(end[:,g],r+1)-np.maximum(beg[:,g],l))
        np.maximum(miss[side],slots[side]-seats,out=miss[side])
    return miss[0]+miss[1]

# Baseline holes even if every outsider were red-adjacent to the anchor.
base = [np.column_stack([unfillable(z,31,d,False) for z in range(4)])
        for d in (0,1)]
baset = [b.sum(axis=1) for b in base]

assignments = [h for h in product((0,1),repeat=4) if sum(h)>=2]
basic, hall, kept = {},{},{}
for hi in assignments:
    red = 15-np.array(hi)
    basic[hi] = (cyc <= red+np.roll(red,-1)).all(axis=1)
    hall[hi] = basic[hi].copy()
    smax = (8-(4-sum(hi)))//2
    kept[hi] = basic[hi] & (baset[0]<=smax) & (baset[1]<=smax)

for mask in range(1,32):
    gs = [g for g in range(5) if mask>>g&1]
    demand = G[:,gs].sum(axis=1)
    cap = np.column_stack([sum((G[:,g] for g in gs if z in flanks[g]),
                               start=np.zeros(n,dtype=np.int16)) for z in range(4)])
    extra = [np.column_stack([unfillable(z,mask,d,True) for z in range(4)])-base[d]
             for d in (0,1)]
    assert all((u>=0).all() for u in extra)
    # Assign one missed flank to each seat in gs. An assigned red contact
    # can only fill a slot allowing one of that anchor's selected seats.
    # Each red contact NOT assigned there can rescue at most one more
    # slot. Give the four anchors the entire remaining empty-slot budget.
    for hi in assignments:
        red = 15-np.array(hi)
        smax = (8-(4-sum(hi)))//2
        ok = demand <= np.minimum(cap,red).sum(axis=1)
        hall[hi] &= ok
        kept[hi] &= ok
        for d in (0,1):
            supply = np.minimum(cap,red-extra[d]).sum(axis=1)
            kept[hi] &= demand <= supply+smax-baset[d]

def union(d): return np.logical_or.reduce(list(d.values()))
b,h,k = map(union,(basic,hall,kept))
print("placements up to linear reflection, basic / gap Hall / plus peeling:",
      int(b.sum()),int(h.sum()),int(k.sum()))
print("degree-labelled branches:",sum(map(np.sum,basic.values())),
      sum(map(np.sum,hall.values())),sum(map(np.sum,kept.values())))
print("largest cyclic gap: (basic, Hall, peeled)")
for j in range(9,31):
    m = cyc.max(axis=1)==j
    if (b&m).any():
        print(j,tuple(int((q&m).sum()) for q in (b,h,k)))
print("first new peeling exclusions",A[h&~k][:12].tolist())

# For a 30-seat gap all 15 red neighbors of each flank lie in the gap.
# In circular coordinates A=0,B=31; J=1..30. Put the cut immediately
# before c, 1<=c<=16 up to reflection. In physical order the trailing
# part of J precedes B, and the initial part follows A. Let p be the
# number of A-blue seats in 1..c-1 and q the number of B-blue seats in
# c..30. The p and q sets are red-complete to each other (a blue edge
# would close a five-perimeter via A,B and an exterior vertex).
# B on the q side, or A on the p side, enlarges the red rectangle by
# one. A red ordered separated K5,5 immediately gives BOTH red P10s.
def slotcounts(pos,d):
    L = sum(not row and l<pos<=r for l,r,row in schedule(d))
    R = sum(row and l<=pos<r for l,r,row in schedule(d))
    return L,R
print("30-gap internal cuts: p -> minimum empty slots (max over schedules)")
for c in range(1,17):
    m = c-1
    az,bz = 40-c,31-c
    surv = {}
    for p in range(m+1):
        q = 15-m+p
        if min(q+1,p)>=5 or min(q,p+1)>=5:
            continue
        required = 0
        for d in (0,1):
            empty = 0
            for z,rl,rr in ((az,q,15-q),(bz,15-p,p)):
                sl,sr = slotcounts(z,d)
                empty += max(0,sl-rl)+max(0,sr-rr)
            required = max(required,empty)
        if required<=3:
            surv[p]=required
    print(c,surv)
print("These are necessary-condition survivors, not K40 colorings.")
```
