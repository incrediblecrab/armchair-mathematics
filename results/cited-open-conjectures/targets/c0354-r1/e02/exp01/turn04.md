```python
from math import comb
from functools import lru_cache
from time import monotonic
import numpy as np

def bits(x):
    return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")

def members(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def covered(D):
    # Either one split or a rational convex combination of two splits.
    if (D >= 0).all(axis=1).any():
        return True
    if (D.max(axis=0) < 0).any():
        return False
    rows = D.tolist()
    for i,a in enumerate(rows):
        for b in rows[:i]:
            lo,ld,hi,hd = 0,1,1,1
            for x,y in zip(a,b):
                if x < 0 and y < 0:
                    break
                if y < 0 and -y*ld > lo*(x-y):
                    lo,ld = -y,x-y
                if x < 0 and y*hd < hi*(y-x):
                    hi,hd = y,y-x
                if lo*hd > hi*ld:
                    break
            else:
                return True
    return False

def run(s,deadline):
    d,e = divmod(s,2)
    powers = [(i,j) for i in range(d+1) for j in range(d+1-i)]
    index = {x:i for i,x in enumerate(powers)}
    Z = 1<<s
    zrange = np.arange(Z)
    k = np.zeros(Z,np.int16)
    H = np.zeros((Z,Z),np.int16)
    for j in range(s):
        k += ((zrange>>j)&1).astype(np.int16)
        np.maximum(H,k[:,None]+k[None,:]-(j+1),out=H)
    L = H+s-k[:,None]-k[None,:]
    typ = [(z,u,v) for z in range(Z) for u in range(1+int(H[z,z])//2)
           for v in range(1+int(L[z,z])//2)]
    zs,us,vs = np.array(typ,np.int16).T
    groups = {}
    for i,(z,u,v) in enumerate(typ):
        r = bits((H[z,zs]>=us+u)&(L[z,zs]>=vs+v))
        assert r & (1<<i)
        groups.setdefault(r,[]).append(i)
    del H,L
    rows = list(groups)
    N,C = len(typ),len(rows)
    reps = np.array([groups[r][0] for r in rows])
    adj = [bits(np.unpackbits(np.frombuffer(r.to_bytes((N+7)//8,"little"),np.uint8),
                              bitorder="little")[reps]) for r in rows]
    full = (1<<C)-1
    bad = [full^r for r in adj]
    drop = [sum(1<<j for j in members(r) if not (adj[j]&bad[i]))
            for i,r in enumerate(adj)]
    idx = np.array([index[u,v] for _,u,v in typ])
    coeff = np.array([np.bincount(idx[groups[r]],minlength=len(index)) for r in rows],
                     dtype=np.int64)
    def factor(a,u):
        return sum(comb(2*a,i) for i in range(a-u+1))
    products = np.array([[(1<<e)*factor(a,u)*factor(d-a,v) for u,v in powers]
                         for a in range(d+1)],dtype=np.int64)
    def val(p,q):
        return [comb(p,u)*comb(q,v) for u,v in powers]
    probes = [(2,2),(2,3),(3,2),(7,19),(19,7),(24,24),(100,100),(2,100),(100,2)]
    M = np.array([val(p,q) for p,q in probes],np.int64).T
    PM = (products@M).max(axis=0)
    top = coeff.sum(axis=0)
    def K(m,t):
        r = m-(m-t)%2
        return (1<<(m-r))*sum(comb(r,j) for j in range((r-t)//2+1))
    for j,(p,q) in enumerate(probes):
        assert int(PM[j]) == max(K(p+i,p)*K(q+s-i,q) for i in range(s+1))
        assert int(top@M[:,j]) == sum(comb(p+q+s,min(i,s-i)) for i in range(s+1))

    # Binomial-basis change by exact forward differences at the origin.
    # A cone represents (p,q)=(B,B)+x*(a,b)+y*(c,f), x,y nonnegative integers.
    # The mediant partitions each unimodular cone into two unimodular cones.
    inv = np.array([[(-1)**(i+j-h-k)*comb(i,h)*comb(j,k) if h<=i and k<=j else 0
                     for i,j in powers] for h,k in powers],dtype=np.int64)
    overflow_bound = sum(int(t)*v for t,v in zip(top,val(512,512))) * 2**d
    assert overflow_bound < 2**63 and np.all(products<=top)

    @lru_cache(None)
    def transform(B,a,b,c,f):
        assert a*f-b*c == 1
        args = [(B+a*i+c*j,B+b*i+f*j) for i,j in powers]
        assert max(max(x) for x in args)<=512
        E = np.array([val(p,q) for p,q in args],np.int64).T @ inv
        assert E.min()>=0
        return E

    def cone(D,B,a,b,c,f,depth):
        if covered(D@transform(B,a,b,c,f)):
            return True
        if not depth:
            return False
        return (cone(D,B,a,b,a+c,b+f,depth-1) and
                cone(D,B,a+c,b+f,c,f,depth-1))

    # For B>2 cover the omitted strips by a finite square plus translated rays.
    @lru_cache(None)
    def strips(B):
        R = 8*B+32
        grid = [(p,q) for p in range(2,B) for q in range(2,R)]
        grid += [(p,q) for q in range(2,B) for p in range(B,R)]
        G = np.array([val(p,q) for p,q in grid],np.int64).T
        A = np.array([[[comb(h,v if sw else u)*comb(R,(u if sw else v)-j)
                        if j<=(u if sw else v) else 0 for j in range(d+1)]
                       for u,v in powers] for h in range(2,B) for sw in (False,True)],
                     np.int64).transpose(1,0,2).reshape(len(index),-1)
        return G,(products@G).max(axis=0),A

    def strip_ok(D,poly,B):
        if B==2:
            return True
        G,PG,A = strips(B)
        if np.any(poly@G>PG):
            return False
        DD = (D@A).reshape(d+1,-1,d+1)
        return all(covered(DD[:,j,:]) for j in range(DD.shape[1]))

    @lru_cache(50000)
    def certify(key):
        poly = np.array(key,np.int64)
        if np.any(poly@M>PM):
            return None
        D = products-poly
        for B,depth in [(2,0),(2,1),(8,0),(2,4),(8,4),(24,4),(24,7)]:
            if cone(D,B,1,0,0,1,depth) and strip_ok(D,poly,B):
                return B,depth
        return None

    hist,hard = {},[]
    nodes = 0
    stack = [full]
    while stack and monotonic()<deadline:
        S = stack.pop()
        nodes += 1
        mask = np.unpackbits(np.frombuffer(S.to_bytes((C+7)//8,"little"),np.uint8),
                             bitorder="little",count=C).view(np.bool_)
        poly = coeff[mask].sum(axis=0)
        anchor = certify(tuple(poly.tolist()))
        if anchor is not None:
            hist[anchor] = hist.get(anchor,0)+1
            continue
        best,branch = (-1,-1),None
        for i in members(S):
            x = S&bad[i]
            if not x:
                continue
            y = S&drop[i]
            a,b = x.bit_count(),y.bit_count()
            score = min(a,b),max(a,b)
            if score>best:
                best,branch = score,(x,y)
        if branch:
            stack.extend(S^x for x in branch)
        else:
            hard.append(poly.tolist())
            gap = poly@M-PM
            if gap.max()>0:
                t = int(gap.argmax())
                print("CANDIDATE requiring direct check",s,probes[t],"P/gain",
                      int(PM[t]),int(gap[t]),"types",
                      [typ[k] for j in members(S) for k in groups[rows[j]]],flush=True)
                return True
    print("slack",s,"profiles/classes",N,C,"nodes",nodes,"certificate counts",hist,
          "pending",len(stack),"unresolved clique polynomials",len(hard),
          "ALL p,q>=2 EXCLUDED" if not stack and not hard else "NOT universally excluded",
          "unresolved",hard[:8],flush=True)
    return False

end = monotonic()+275
for s,budget in [(5,10),(7,20),(9,50),(11,190)]:
    if monotonic()>=end or run(s,min(end,monotonic()+budget)):
        break
```
