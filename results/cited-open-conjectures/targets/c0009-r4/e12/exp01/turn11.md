```python
from itertools import combinations, product
from collections import Counter
import numpy as np

# Thirty-seat gap, all remaining internal cuts. Put A=0, B=31,
# J=1..30, E=32..39 clockwise. X sees A, Y sees B. Encode each
# interior vertex by a letter in the ordered alphabet
#                 Y3 < Y2 < Y1 < X1 < X2 < X3.
# In J *every* weak inversion is red: within X or Y by flank
# neighborhood rank, and from X to Y by the A,i,j,B,e perimeter.
# A six-dimensional lattice path now tests all interleavings at once.
ep = list(combinations(range(8),2))
ii,jj = np.array(ep).T
groups = {}
for ma,mb in product(range(256), repeat=2):
    out,inc = ma & ~mb & 255, mb & ~ma & 255
    if not out or not inc: continue
    e = np.array([bool((out>>i) & (inc>>j) & 1) for i,j in ep])
    if not e.any(): continue
    rr = np.full(8,7)
    np.subtract.at(rr,ii[e],1)
    np.subtract.at(rr,jj[e],1)
    groups.setdefault((ma.bit_count(),mb.bit_count()),[]).append(
        ([ma>>i&1 for i in range(8)],[mb>>i&1 for i in range(8)],rr,e))
groups = {k:tuple(np.array(z,np.int16) for z in zip(*rows))
          for k,rows in groups.items()}

def profiles(m):
    return [t for t in product(range(9),range(10-m),range(2+m))
            if sum(t)==15]

def lower_holes(c,p,q):
    ans = 0
    for d in (0,1):
        l,r = 0,39
        slots = [[0,0],[0,0]]
        for h in range(8):
            row = (h+d)%2==0
            for z,pos in enumerate((40-c,31-c)):
                slots[z][row] += (l<=pos<r if row else l<pos<=r)
            if row: r-=1
            else: l+=1
        ans = max(ans,sum(max(0,s-t) for counts,avail in
                  zip(slots,((q,15-q),(15-p,p))) for s,t in zip(counts,avail)))
    return ans

best = {(c,p):np.full(28,999,np.int16)
        for c in range(1,17) for p in range(c)
        if lower_holes(c,p,16-c+p)<=3}
stats = Counter()

def test(a,b,X,Y,extdebt):
    T = np.array(Y[::-1]+X,np.int16)
    lost = (8,b,0,0,a,8)
    shape = tuple(map(int,T+1))
    stride = np.array([np.prod(shape[r+1:],dtype=int) for r in range(6)])
    P = np.indices(shape,dtype=np.int16).reshape(6,-1)
    Q = T[:,None]-P
    total = P.sum(axis=0)
    n = len(total)
    layers = [np.flatnonzero(total==i) for i in range(31)]

    # K(S) counts guaranteed common red neighbors among A,B,E of a
    # nonempty set of letters. If both low exterior masks are needed,
    # use only the unconditional intersection bound a+b-8.
    def common(S,clique=False):
        flank = int(max(S)<=2 or min(S)>=3)
        if 2 in S or 3 in S: exterior = 0
        elif 1 in S and 4 in S: exterior = max(0,a+b-8)
        elif 1 in S: exterior = b
        elif 4 in S: exterior = a
        else: exterior = max(a,8-a,b,8-b) if clique else 8
        # Low-mask vertices form a red clique; a same-rank class gives
        # the bound above when the whole exterior is common. A,B are
        # blue to E, hence cannot AUGMENT that exterior red clique.
        return max(flank,exterior) if clique else flank+exterior

    ok = np.ones(n,bool)
    for s in range(6):
        for r in range(s+1):
            # All earlier s's, all later r's, plus a common red clique.
            S = {r,s}
            ok &= (P[s]==0)|(Q[r]==0)|(P[s]+Q[r]+common(S,True)<=9)

    # Cost of appending r at a state P: count ALL its forced red
    # neighbors in J on either side, the missed flank, and E. No
    # double counting within a degree or between deficit budgets.
    weight = np.empty((6,n),np.int16)
    for r in range(6):
        weight[r] = np.maximum(0,T[r]+lost[r]-14+
                               P[r+1:].sum(axis=0)+Q[:r].sum(axis=0))
    fw = np.full(n,99,np.int16)
    bw = fw.copy()
    if ok[0]: fw[0]=0
    if ok[-1]: bw[-1]=0
    for h in range(1,31):
        ids = layers[h][ok[layers[h]]]
        for r in range(6):
            j = ids[P[r,ids]>0]
            i = j-stride[r]
            fw[j] = np.minimum(fw[j],fw[i]+weight[r,i])
    if fw[-1]+extdebt.min()>6: return
    stats["profiles passing entire-word degree DP"] += 1
    for h in range(29,-1,-1):
        ids = layers[h][ok[layers[h]]]
        for r in range(6):
            i = ids[Q[r,ids]>0]
            j = i+stride[r]
            bw[i] = np.minimum(bw[i],bw[j]+weight[r,i])

    # The physical order is [late part Q], B,E,A, [early part P].
    # On one wing select ANY nonempty subset S of letters present.
    # All selected seats see K(S) central vertices in red, as well as
    # all sufficiently low/high letters on the opposite wing. Five
    # on each side force a separated red K5,5 and hence a red P10.
    ids = np.flatnonzero((total<=15)&(fw+bw+extdebt.min()<=6))
    if not len(ids): return
    u,w = P[:,ids],Q[:,ids]
    valid = np.ones(len(ids),bool)
    for mask in range(1,64):
        S = [r for r in range(6) if mask>>r&1]
        k = common(S)
        valid &= ~((u[S].sum(axis=0)>=5)&(w[:min(S)+1].sum(axis=0)+k>=5))
        valid &= ~((w[S].sum(axis=0)>=5)&(u[max(S):].sum(axis=0)+k>=5))
    ids = ids[valid]
    if not len(ids): return
    stats["profiles passing some internal cut rectangle test"] += 1
    earlyX = P[3:,ids].sum(axis=0)
    for (c,p),value in best.items():
        subset = ids[(total[ids]==c-1)&(earlyX==p)]
        if len(subset):
            inner = (fw[subset]+bw[subset]).min()
            np.minimum(value,inner+extdebt,out=value)

for (a,b),(ma,mb,rr,edges) in groups.items():
    for X,Y in product(profiles(a),profiles(b)):
        red = rr+X[2]+Y[2]+ma*X[1]+mb*Y[1]
        debt = np.maximum(0,red-14).sum(axis=1)
        high = edges & (red[:,ii]<=14) & (red[:,jj]<=14)
        val = np.where(high,debt[:,None],99).min(axis=0)
        if val.min()>6: continue
        stats["exterior-feasible profiles"] += 1
        test(a,b,X,Y,val)

print("profile counts:",dict(stats))
remain = 0
for c in range(1,17):
    line = []
    for (k,p),v in best.items():
        if k!=c: continue
        q = 16-c+p
        limit = 6-2*lower_holes(c,p,q)
        n = int((v<=limit).sum())
        if n: line.append((p,q,n,int(v.min()),limit))
        remain += n
    print("cut",c,"surviving (p,q,high-pair count,min forced debt,budget)",line)
print("remaining labelled (cut,p,high pair) branches:",remain,
      "(both labels retained at centered cut)")
print("A lattice path is only a necessary-condition witness, not a K40 coloring.")
```
