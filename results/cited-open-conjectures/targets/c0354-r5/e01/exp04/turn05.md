```python
from functools import cache
from math import comb
from time import monotonic
import numpy as np

# Certify whole parameter triples (all splits, marks and credit lists),
# including multi-step credits at the larger tied optima of the last run.
@cache
def ball(m):
    return [sum(comb(m,j) for j in range(k+1)) for k in range(m+1)]

@cache
def lookup(m):
    return np.array([0]+ball(m), dtype=np.int64)

@cache
def choose(m):
    return np.array([comb(m,i) for i in range(m+1)], dtype=np.int64)

def profile(u,mask,free=0):
    # Bits 0..free-1 are unspecified. On negative ranks use none of
    # these steps; on positive ranks use all. This pointwise upper
    # envelope dominates every genuine completion, since more credit
    # can only enlarge the family. free=0 gives the genuine profile.
    L = u+1
    a = [0]*(L+1)
    for i in range(L//2+1):
        t = (mask>>i).bit_count()
        a[i] = -t
        a[L-i] = t+max(0,free-i)
    return a

def optimizer(p,q,r,s,u,v):
    x,y = p+2*r,q+2*s
    assert x+y+1 <= 62 and v>=1
    L = v+1
    h = L//2
    i,j = np.arange(u+1),np.arange(v+1)
    t = np.arange(-h,h+1)
    # Here i counts marked X omissions and j counts marked Y ones.
    X = choose(u)[:,None]*lookup(x-u)[np.clip(r-i[:,None]+t+1,0,x-u+1)]
    Y,cj = lookup(y-v),choose(v)[None,:,None]

    def run(gs,witness=False):
        g = np.array(gs,dtype=np.int64)
        D = np.zeros((len(gs),L+1,u+1),dtype=np.int64)
        for e in (0,1):
            k = s-j[None,:,None]+g[:,None,i+1-e]+1
            D[:,e:e+v+1,:] += cj*Y[np.clip(k,0,y-v+1)]
        W = D@X
        dp = W[:,h,h:h+1].copy()
        if 2*h!=L:
            dp += W[:,L-h,h:h+1]
        history = []
        for k in range(h-1,-1,-1):
            if witness:
                history.append(dp)
            a = np.arange(h-k+1)
            new = W[:,k,h-a]+W[:,L-k,h+a]
            new[:,0] += dp[:,0]
            new[:,-1] += dp[:,-1]
            if len(a)>2:
                new[:,1:-1] += np.maximum(dp[:,:-1],dp[:,1:])
            dp = new
        vals = dp[:,1:].max(axis=1)  # f must actually be nonzero
        if not witness:
            return vals
        assert len(gs)==1
        a = 1+int(dp[0,1:].argmax())
        mask = 0
        for k,old in enumerate(reversed(history)):
            if a==old.shape[1] or (a and old[0,a-1]>old[0,a]):
                mask |= 1<<k
                a -= 1
        assert a==0 and mask
        return int(vals[0]),profile(v,mask)
    return run

def direct(p,q,r,s,u,v,f,g):
    x,y = p+2*r,q+2*s
    def V(m,k):
        return 0 if k<0 else ball(m)[min(m,k)]
    return sum(comb(u,i)*comb(v,j)*V(x-u,r+f[j+e]-i)*
               V(y-v,s+g[i+1-e]-j)
               for i in range(u+1) for j in range(v+1) for e in (0,1))

for args in ((2,4,2,1,4,3),(2,2,3,2,5,6),(3,2,1,3,3,5)):
    p,q,r,s,u,v = args
    run = optimizer(*args)
    hu,hv = (u+1)//2,(v+1)//2
    fs = [profile(v,m) for m in range(1,1<<hv)]
    for k in range(hu+1):
        for m in range(0,1<<hu,1<<k):
            upper = profile(u,m,k)
            for b in range(1<<k):
                g = profile(u,m|b)
                assert all(a<=c for a,c in zip(g,upper))
                N,f = run([g],True)
                assert N==direct(*args,f,g)==max(direct(*args,ff,g) for ff in fs)
                assert N<=int(run([upper])[0])

def product(p,q,d,r):
    return 2*ball(p+2*r)[r]*ball(q+2*(d-r))[d-r]

def mass(m):
    return sum((1<<((u+1)//2))-1 for u in range(1,m+1))

deadline = monotonic()+237
class Budget(Exception):
    pass

def certify(p,q,d):
    B = max(product(p,q,d,r) for r in range(d+1))
    # Count both orientations in the configuration totals even if the
    # p=q complement symmetry only requires doing one computation.
    covered = nodes = exact_leaves = ties = 0
    best_one = -1
    for r in sorted(range(d+1),key=lambda r:-product(p,q,d,r)):
        s = d-r
        if p==q and r>s:
            continue
        x,y = p+2*r,q+2*s
        mult = 2 if p==q and r<s else 1
        for pp,qq,rr,ss,m in ((p,q,r,s,y),(q,p,s,r,x)):
            for v in range(1,m+1):
                args = (pp,qq,rr,ss,0,v)
                run = optimizer(*args)
                N = int(run([[0,0]])[0])
                best_one = max(best_one,N)
                if N>=B:
                    n1,f = run([[0,0]],True)
                    assert n1==direct(*args,f,[0,0])==N
                    print("ONE-SIDED MATCH OR WIN",args,f,[0,0],N,B,flush=True)
                    if N>B:
                        raise SystemExit
        splitcovered = 0
        for u in range(1,x+1):
            if monotonic()>deadline:
                raise Budget
            for v in range(1,y+1):
                args = (p,q,r,s,u,v) if u<=v else (q,p,s,r,v,u)
                ug,vf = args[-2:]
                hu,hv = (ug+1)//2,(vf+1)//2
                nf = (1<<hv)-1
                run = optimizer(*args)
                pending = [(0,hu)]
                while pending:
                    if monotonic()>deadline:
                        raise Budget
                    batch,pending = pending[-32:],pending[:-32]
                    gs = [profile(ug,m,k) for m,k in batch]
                    bounds = run(gs)
                    nodes += len(batch)
                    for (m,k),upper,g in zip(batch,bounds,gs):
                        if k==0:
                            exact_leaves += 1
                        if upper<B or k==0:
                            splitcovered += nf*((1<<k)-int(m==0))
                            if upper>=B:
                                assert m!=0
                                N,f = run([g],True)
                                assert direct(*args,f,g)==N==int(upper)
                                print("PAIRED MATCH OR WIN",args,f,g,N,B,flush=True)
                                if N>B:
                                    raise SystemExit
                                ties += 1
                        else:
                            bit = 1<<(k-1)
                            pending.append((m|bit,k-1))
                            if m or k>1:
                                pending.append((m,k-1))
        assert splitcovered==mass(x)*mass(y)
        covered += mult*splitcovered
    return B,best_one-B,covered,nodes,exact_leaves,ties

done = allpairs = 0
for p,q,d in ((2,2,25),(2,5,24),(6,6,23),(2,2,28),(5,8,23),
              (3,3,27),(2,12,23),(7,8,23),(2,3,28),(4,9,24),
              (3,6,25),(10,10,20)):
    try:
        B,gap,num,nodes,leaves,ties = certify(p,q,d)
    except Budget:
        print("Time limit; omit incomplete triple:",(p,q,d))
        break
    done += 1
    allpairs += num
    print("(n,p,q,d); B; best isolated N-B; nonzero paired tuples covered; "
          "bound nodes, exact leaves, leaves attaining B:",
          (p+q+2*d+1,p,q,d),B,gap,num,nodes,leaves,ties,flush=True)
print("Completed triples, paired tuples certified:",done,allpairs)
```
