```python
import numpy as np
from collections import Counter
import itertools, random, math
from fractions import Fraction

rng = random.Random(36097021)

def wh(x):
    v = np.asarray(x, dtype=np.int64).copy()
    h = 1
    while h < len(v):
        a = v.reshape(-1, 2*h)
        l, r = a[:, :h].copy(), a[:, h:].copy()
        a[:, :h], a[:, h:] = l+r, l-r
        h *= 2
    return v

def put(B,x):
    while x:
        j = x.bit_length()-1
        if j not in B:
            B[j] = x
            return True
        x ^= B[j]
    return False

def table(a,b,r,ext,twist,heavy):
    n = a+b-r+ext
    N = 1<<n
    par = np.array([z.bit_count()%2 for z in range(N)], dtype=np.int8)
    xs = np.arange(N)
    A = [1<<i for i in range(a)]
    B = A[:r]+[1<<i for i in range(a,a+b-r)]
    if twist:
        for _ in range(3*b):
            i,j = rng.sample(range(b),2)
            B[i] ^= B[j]
    s = N//2 if ext else rng.randrange(1,N)
    def side(forms,neg,weights):
        v = sum(w*(1-2*(par[xs&t]^u)) for w,t,u in zip(weights,forms,neg))
        return np.where(v>0,1,-1)
    f = np.where(par[xs&s],side(A,[0]*a,[1]*a),
                 side(B,[rng.randrange(2) for _ in B], [1+2*heavy]+[1]*(b-1)))
    h = wh(f)
    assert h@h==N*N
    return n,par,h

def oracle(n,par,h,p,exact=False):
    # For a selected spectral point s, any output-coordinate bit giving
    # value 1 at s equals 1 on an affine hyperplane through s. Its least
    # possible incidence probability under p is bounded below by
    # min(1/2, min_w (1 + (-1)^(w.s) * normalized_Walsh(p)[w])/2).
    # No choice of translation or other basis vectors enters this bound.
    N=1<<n
    S=np.flatnonzero(h)
    T=int(p.sum())
    z=wh(p)
    q=np.full(N,T,dtype=np.int64)       # numerator of bound, denominator 2*T
    cuts=np.full(N,-1,dtype=np.int32)
    pending=S
    for w in np.argsort(-np.abs(z[1:]))+1:
        if not len(pending) or not z[w]: break
        hit=(par[pending&w]==int(z[w]>0))
        got=pending[hit]
        q[got]=T-abs(int(z[w]))
        cuts[got]=w
        pending=pending[~hit]
    assert np.min(q[S])>0
    if exact:
        # Fixed-point upper rounding keeps both the greedy order and the
        # final arithmetic exact for the upper-bound matroid objective.
        scale=1<<32
        cost={int(s):(2*T*int(h[s])**2*scale+int(q[s])*N*N-1)//(int(q[s])*N*N)
              for s in S}
        B={}
        value=0
        for s in sorted(cost,key=cost.get,reverse=True):
            if put(B,N|s):
                value+=cost[s]
                if len(B)==n: break
        return value<=scale
    E=2*T*(h[S]/N)**2/q[S]
    B={}
    axes=[]
    for i in np.argsort(-E):
        s=int(S[i])
        if put(B,N|s):
            axes.append(s)
            if len(B)==n: break
    a=np.array(axes)
    value=float(sum(2*T*(h[a]/N)**2/q[a]))
    # A subgradient of the energy upper bound, negated and scaled.
    score=np.zeros(len(S))
    for s in a:
        w=cuts[s]
        if w>=0:
            score+=((h[s]/N)*(2*T/q[s]))**2*(par[(S^s)&w]==0)
    return value,score

def test(n,par,h,limit):
    N=1<<n
    S=np.flatnonzero(h)
    p0=(h!=0).astype(np.int64)
    def check(p):
        return oracle(n,par,h,p,True)
    if check(p0): return "uniform support",0
    for power in (1,2):
        p=np.abs(h)**power
        if check(p): return "absolute Walsh power "+str(power),0
    x=p0[S]/len(S)
    best=math.inf
    for t in range(limit):
        p=np.zeros(N,dtype=np.int64)
        p[S]=1+np.rint(x*(1<<29)).astype(np.int64)
        val,score=oracle(n,par,h,p)
        best=min(best,val)
        if val<=1+1e-10 and check(p): return "optimized exact distribution",t
        if np.max(score)==0: break
        # Mirror descent; keep the optimizer approximate, certificates exact.
        y=(score-score.max())/(score.max()*math.sqrt(1+t/8))
        x=x*np.exp(2*y)
        x=x/x.sum()
    return "unresolved",round(best,5)

counts=Counter()
records=[]
for a,b in [(3,7),(5,5),(5,7),(7,7),(7,9),(9,9)]:
    cc=Counter()
    for r,ext,twist,heavy in itertools.product(range(1,a+1),range(2),range(2),range(2)):
        if not 8<=a+b-r+ext<=12: continue
        n,par,h=table(a,b,r,ext,twist,heavy)
        ans,aux=test(n,par,h,32)
        cc[ans]+=1
        counts[ans]+=1
        if ans=="unresolved":
            records.append((aux,(a,b,r,ext,twist,heavy),np.count_nonzero(h)))
    print("branch sizes",(a,b),dict(cc),flush=True)
print("totals",dict(counts))
print("lowest unresolved universal-certificate upper bounds:", sorted(records)[:12])
print("highest:",sorted(records,reverse=True)[:6])
```
