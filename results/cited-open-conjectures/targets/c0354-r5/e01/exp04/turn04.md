```python
from math import comb
from fractions import Fraction
from itertools import accumulate
from time import monotonic
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def ball(n,k):
    return sum(C(n,i) for i in range(min(n,k)+1))

# Test exact ties between optimal splits. For every mark size, test EVERY
# single-step tail position on each side. Track actual additions to the split
# product separately: a nearly tied subfamily cannot be a counterexample.
def sides(m,r,dtype):
    keys,table = [],[]
    for w in range(1,m+1):
        m0 = m-w
        choose = [C(w,i) for i in range(w+1)]
        lower = list(accumulate(C(m0,i) for i in range(m0+1)))
        def body(k):
            return 0 if k<0 else lower[min(m0,k)]
        # Total defect count <=r, =r, =r+1. Prefix sums by marked defects.
        rows = [[0]+list(accumulate(choose[i]*func(r-i) for i in range(w+1)))
                for func in (body,lambda k:C(m0,k),lambda k:C(m0,k+1))]
        for a in range((w+1)//2):
            keys.append((w,a))
            table.append([[[row[max(0,a-b+1)],row[-1]-row[w+1-a-b]]
                           for row in rows] for b in (0,1)])
    return keys,np.array(table,dtype=dtype)

def direct(p,q,r,s,u,v,a,b):
    x,y = p+2*r,q+2*s
    f = [int(j>=v+1-a)-int(j<=a) for j in range(v+2)]
    g = [int(i>=u+1-b)-int(i<=b) for i in range(u+2)]
    X = [ball(x-u,k) for k in range(r+2)]
    Y = [ball(y-v,k) for k in range(s+2)]
    N = retained = 0
    for i in range(min(r+1,u)+1):
        for j in range(min(s+1,v)+1):
            for e in (0,1):
                k,l = r+f[j+e]-i,s+g[i+1-e]-j
                if min(k,l)<0:
                    continue
                wt = C(u,i)*C(v,j)
                N += wt*X[k]*Y[l]
                if i<=r and j<=s:
                    retained += wt*X[min(r-i,k)]*Y[min(s-j,l)]
    return N,N-retained

def scan(p,q,r,s,B):
    x,y = p+2*r,q+2*s
    base = 2*ball(x,r)*ball(y,s)
    dt = np.int64 if x+y+1<=60 else object
    uk,X = sides(x,r,dt)
    vk,Y = sides(y,s,dt)
    # A marginal addition is on defect level r+1 or s+1; a marginal
    # deletion is on level r or s. The four intersection corrections
    # below distinguish gains outside the rectangle from losses inside.
    gy = C(y,s+1)*X[:,:,0,1].sum(axis=1)
    ly = C(y,s)*X[:,:,0,0].sum(axis=1)
    gx = C(x,r+1)*Y[:,:,0,1].sum(axis=1)
    lx = C(x,r)*Y[:,:,0,0].sum(axis=1)
    best = [None,None]
    wins = ties = changed = 0
    for l in range(0,len(uk),48):
        h = min(l+48,len(uk))
        gain = gy[l:h,None]+gx
        loss = ly[l:h,None]+lx
        for e in (0,1):
            A,D = X[l:h,1-e],Y[:,e]
            gain -= A[:,2,0,None]*D[:,1,1]
            gain -= A[:,1,1,None]*D[:,2,0]
            gain += A[:,2,1,None]*D[:,2,1]
            loss -= A[:,1,0,None]*D[:,1,0]
        N = base+gain-loss
        wins += np.count_nonzero(N>B)
        ties += np.count_nonzero(N==B)
        changed += np.count_nonzero(gain>0)
        for k,M in enumerate((N,np.where(gain>0,N,-1))):
            i,j = np.unravel_index(M.argmax(),M.shape)
            val = int(M[i,j])
            if val<0 or (best[k] and val<=best[k][0]):
                continue
            u,b = uk[l+i]
            v,a = vk[j]
            best[k] = (val,int(gain[i,j]),(p,q,r,s,u,v,a,b),
                       int(base+gx[j]-lx[j]),int(base+gy[l+i]-ly[l+i]))
    for rec in best:
        if rec:
            assert direct(*rec[2])==rec[:2]
    return best,len(uk)*len(vk),changed,int(wins),int(ties)

# Check the maxima and the count of product-external families independently.
args = 2,3,2,1
x,y = 6,5
B = 2*ball(x,2)*ball(y,1)
expected = [direct(*args,u,v,a,b) for u in range(1,x+1) for v in range(1,y+1)
            for a in range((v+1)//2) for b in range((u+1)//2)]
best,total,changed,_,_ = scan(*args,B)
assert total==len(expected) and changed==sum(g>0 for _,g in expected)
assert [rec[0] for rec in best]==[max(n for n,g in expected),
                                  max(n for n,g in expected if g>0)]

start = monotonic()
totals = [0]*4
closest = exterior = None
for p,d in [(2,25),(3,33),(5,39),(10,35),(2,49),(8,47),(16,45),
            (3,65),(2,75),(12,61),(4,85),(2,99)]:
    q = p
    n = 2*p+2*d+1
    P = [2*ball(p+2*r,r)*ball(q+2*(d-r),d-r) for r in range(d+1)]
    B = max(P)
    mid = d//2
    assert P[mid]==P[mid+1]==B
    for r in (mid,mid-1):
        # The complementary split has exactly the same profile scores.
        s = d-r
        best,*counts = scan(p,q,r,s,B)
        totals = [c+z for c,z in zip(counts,totals)]
        for k,rec in enumerate(best):
            if rec is None:
                continue
            N,G,args,Nf,Ng = rec
            entry = (Fraction(N,B),args,N,B,N-B,G,G+P[r]-N,Nf,Ng)
            if k==0 and (closest is None or entry[0]>closest[0]):
                closest = entry
            if k==1 and (exterior is None or entry[0]>exterior[0]):
                exterior = entry
            if N>B:
                print("WIN: N/B,(p,q,r,s,u,v,f_step,g_step),N,B,N-B,gained,lost,Nf,Ng",
                      entry,flush=True)
                raise SystemExit
        print("n,p,d,r; pairs, externally adding, wins, ties; best gaps overall/external:",
              (n,p,d,r),counts,[rec[0]-B if rec else None for rec in best],flush=True)
    if monotonic()-start>175:
        break
print("total paired single-step configurations, adding to own split, wins, ties:",totals)
print("records: N/B,(p,q,r,s,u,v,f_step,g_step),N,B,N-B,gained,lost,Nf,Ng")
print("best overall:",closest)
print("best with actual additions:",exterior)
```
