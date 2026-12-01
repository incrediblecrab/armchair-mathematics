```python
import itertools, math
from functools import lru_cache
from fractions import Fraction
import numpy as np

pts = [(i % 3, i // 3) for i in range(9)]
lines = [sum(1 << i for i,(x,y) in enumerate(pts) if (a*x+b*y)%3 == c)
         for a,b in [(1,0),(0,1),(1,1),(1,2)] for c in range(3)]
N = np.array([[(l >> i)&1 for l in lines] for i in range(9)], dtype=np.int32)
E = np.eye(9,dtype=np.int32)
grp = []
for a,b,c,d in itertools.product(range(3),repeat=4):
    if (a*d-b*c)%3:
        for h,k in pts:
            act = [0]
            for x,y in pts:
                bit = 1 << ((a*x+b*y+h)%3 + 3*((c*x+d*y+k)%3))
                act += [m|bit for m in act]
            grp.append(act)
grp = np.asarray(grp,dtype=np.int16)
rep = grp.min(axis=0)
bases = sorted(int(u) for u in set(rep) if int(u).bit_count() >= 2)
p9 = np.array([i.bit_count() for i in range(512)],dtype=np.uint8)
p12 = np.array([i.bit_count() for i in range(4096)],dtype=np.uint8)
pop = (p9[:,None]+p12).ravel()
forms = np.array(list(itertools.product(range(3),repeat=9)),dtype=np.int32)

def rank3(mark):
    A = np.column_stack((N,E))
    if mark >= 0:
        A[:,12] += N[:,mark]
    zeros = ((forms@A)%3==0).astype(np.int32) @ (1<<np.arange(21,dtype=np.int32))
    count = np.bincount(zeros,minlength=1<<21).astype(np.int32)
    for i in range(21):
        v = count.reshape(-1,2,1<<i)
        v[:,0] += v[:,1]
    lut = np.full(3**9+1,255,np.uint8)
    for k in range(10):
        lut[3**k] = min(9-k,8)
    rr = lut[count]
    assert rr.max()==8 and rr[4095]==6
    return rr

def levels(n):
    out = []
    for k in range(10):
        C = np.array(list(itertools.combinations(range(n),k)),dtype=np.int32)
        m = (1<<C).sum(axis=1,dtype=np.int32)
        ids = np.full(1<<n,-1,dtype=np.int32)
        ids[m] = np.arange(len(C))
        out.append((C,m,ids))
    return out

def rankQ(mark):
    A = N if mark<0 else np.column_stack((N,N[:,mark]+E[:,0]))
    n = A.shape[1]
    R,C = levels(9),levels(n)
    z = np.zeros((512,1<<n),dtype=np.uint8)
    prev = np.ones((1,1),dtype=np.int32)
    for k in range(1,10):
        rs,rm,_ = R[k]
        cs,cm,_ = C[k]
        j = cs[:,-1]
        subc = C[k-1][2][cm^(1<<j)]
        det = np.zeros((len(rs),len(cs)),dtype=np.int32)
        for t in range(k):
            i = rs[:,t]
            subr = R[k-1][2][rm^(1<<i)]
            term = A[i[:,None],j]*prev[subr[:,None],subc]
            det += term if (k-1-t)%2==0 else -term
        z[rm[:,None],cm] = k*(det!=0)
        prev = det
    for i in range(n):
        v = z.reshape(512,-1,2,1<<i)
        np.maximum(v[:,:,0],v[:,:,1],out=v[:,:,1])
    for i in range(9):
        v = z.reshape(-1,2,1<<i,1<<n)
        np.maximum(v[:,0],v[:,1],out=v[:,1])
    u = np.arange(512)
    units = u if mark<0 else u&~1
    rr = z[511^units,:4096].copy()
    if mark>=0:
        rr[1::2] = z[511^units[1::2],4096:]
    rr += p9[units,None]
    return np.minimum(rr,8).ravel()

euler = [(1,),(1,)]
for r in range(2,9):
    prev = (0,)+euler[-1]+(0,)
    euler.append(tuple((i+1)*prev[i+1]+(r-i)*prev[i] for i in range(r)))

def theorem41(rr):
    @lru_cache(None)
    def H(F):
        r = int(rr[F])
        if r==F.bit_count():
            return euler[r]
        bits = [1<<j for j in range(21) if F&(1<<j)]
        m = np.arange(1<<len(bits),dtype=np.int32) if F&(F+1)==0 else np.zeros(1<<len(bits),dtype=np.int32)
        if F&(F+1):
            for j,b in enumerate(bits):
                k = 1<<j
                m[k:2*k] = m[:k]+b
        ranks = rr[m]
        # mu(X,F) is the alternating sum over spanning supersets of X.
        # It vanishes when X is not a flat of the restriction to F.
        mu = (ranks==r).astype(np.int32)
        for j in range(len(bits)):
            v = mu.reshape(-1,2,1<<j)
            v[:,0] -= v[:,1]
        out = [abs(int(mu[0]))]+[0]*(r-1)
        ix = np.flatnonzero((mu!=0)&(ranks+2<=r))
        for k in range(r-1):
            q = ix[ranks[ix]==k]
            if not len(q):
                continue
            w = mu[q] if (r-k)%2==0 else -mu[q]
            assert w.min()>0
            subsets = m[q]
            B = euler[k]
            total = int(w.sum())
            P = [total*b for b in B]
            for j in np.flatnonzero(pop[subsets]!=k):
                hx = H(int(subsets[j]))
                weight = int(w[j])
                for i,(x,b) in enumerate(zip(hx,B)):
                    P[i] += weight*(x-b)
            for i,y in enumerate(P):
                for j in range(1,r-k):
                    out[i+j] += y
        assert out==out[::-1]
        return tuple(out)
    return H

def gamma(h):
    d = len(h)-1
    g = []
    for j in range(d//2+1):
        g.append(h[j]-sum(math.comb(d-2*i,j-i)*v for i,v in enumerate(g)))
    return tuple(g)

def score(g):
    a,b,c,d = g
    D = b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d
    return Fraction(D,(a*d)**2)

cases = {}
best = {}
L = None
for mark in (-1,0,1):
    if mark<0:
        todo = [(u,u) for u in bases]
    else:
        stab = grp[(grp[:,1]==1)&(grp[:,lines[mark]]==lines[mark])]
        todo = [(u,w) for u in best.values()
                for w in sorted({int(stab[:,v].min()) for v in np.flatnonzero(rep==u) if v&1})]
    for f,ranker in [(3,rank3),(0,rankQ)]:
        H = theorem41(ranker(mark))
        if mark==-1 and f==3:
            L = gamma(H(4095))
            assert L==(231,6187,10019)
        for u,w in todo:
            cases[mark,u,w,f] = gamma(H(4095|(w<<12)))
        if f==3 and mark==-1:
            print("4.1 all-units H ascending:",H((1<<21)-1),flush=True)
            assert cases[-1,11,11,3]==(987,129355,1135366,1093972)
        H.cache_clear()
        del H
        print("reconstructed",mark,f,len(todo),flush=True)
    if mark==-1:
        for s in range(2,10):
            best[s] = min((u for u in bases if u.bit_count()==s),key=lambda u:score(cases[-1,u,u,3]))

def eval_scaled(g,p,q):
    d=len(g)-1
    return sum(c*p**i*q**(d-i) for i,c in enumerate(g))

keys = [k[:3] for k in cases if k[-1]==3]
benchmark = Fraction(761899719272148281455,97155070713177708)
rs = {}
gain = {}
for k in keys:
    z = k[1].bit_count()-1
    g = cases[k+(3,)]
    rs[k] = tuple(x-z*y for x,y in zip(g,(0,)+L))
    gain[k] = (score(rs[k])-score(g))/score(rs[k])

print("best",best,"count",len(keys))
for s,u in best.items():
    k = (-1,u,u)
    g = cases[k+(3,)]
    print("s base mask, floor S(G), floor S(residual), direct gain in basis points (floor)",
          s,u,int(score(g)),int(score(rs[k])),int(10000*gain[k]))
for f in (3,0):
    moves = [k for k in keys if k[0]>=0]
    cmp = []
    for k in moves:
        x = score(cases[k+(f,)])
        y = score(cases[-1,k[1],k[1],f])
        cmp.append((x>y)-(x<y))
    print("field",f,"moves below/equal/above unmoved",tuple(cmp.count(j) for j in (-1,0,1)),
          "below log baseline/moves",sum(score(cases[k+(f,)])<benchmark for k in keys if k[0]<0),
          sum(score(cases[k+(f,)])<benchmark for k in moves))
    margins = [min(-eval_scaled(cases[k+(f,)],-1,10) for k in keys),
               min(eval_scaled(cases[k+(f,)],-1,2) for k in keys)]
    print("old separator margins",margins)
print("residual cubic min constant and leading:",min(v[0] for v in rs.values()),min(v[-1] for v in rs.values()))
for p,q,sign in [(-3,5,1),(-1,2,1),(-1,20,-1),(-1,32,-1)]:
    vals=[sign*eval_scaled(v,p,q) for v in rs.values()]
    print("cut",p,q,"min signed residual",min(vals),"scaled G_L",eval_scaled(L,p,q))
for name,k in [('min-gain',min(gain,key=gain.get)),('max-gain',max(gain,key=gain.get))]:
    print(name,k,"fractional gain",gain[k],"basis points floor",int(10000*gain[k]))
k=(-1,511,511)
print("best exact residual S",score(rs[k]),"winning improvement vs log in basis points floor",
      int(10000*(1-score(cases[k+(3,)])/benchmark)))
```
