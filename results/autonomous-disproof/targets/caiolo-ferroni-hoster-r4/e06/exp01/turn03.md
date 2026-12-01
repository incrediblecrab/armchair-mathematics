```python
from itertools import product
from functools import reduce, lru_cache
from collections import Counter
from math import comb, gcd
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()

def graph(n,kind):
    if kind == "prism":
        a = n//2
        es = [(s+i,s+(i+1)%a) for s in (0,a) for i in range(a)] + [(i,a+i) for i in range(a)]
    else:
        es = [(i,(i+1)%n) for i in range(n)] + [(0,2),(1,n//2),(2,n-2),(0,n//2+1)]
    return sorted({tuple(sorted(e)) for e in es})

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if a:
        g = reduce(gcd,a,0)
        return [v//g for v in a]
    return a

def sturm(row):
    P = primitive(list(map(int,row)))
    seq = [P,primitive([i*P[i] for i in range(1,len(P))])]
    while seq[-1]:
        a,b = seq[-2][:],seq[-1]
        while len(a) >= len(b):
            j = len(a)-len(b)
            c = a[-1]*(1 if b[-1] > 0 else -1)
            a = [abs(b[-1])*x for x in a]
            for i,y in enumerate(b):
                a[i+j] -= c*y
            a = primitive(a)
        seq.append([-v for v in a])
    seq.pop()
    if len(seq[-1]) > 1:
        Q = sp.Poly.from_list(P[::-1],sp.Symbol("t")).sqf_part()
        return sturm(Q.all_coeffs()[::-1])
    def changes(v):
        s = [a>0 for a in v if a]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return len(P)-1,changes([s[-1]*(-1)**(len(s)-1) for s in seq]),changes([s[0] for s in seq])

@lru_cache(None)
def gapmat(r,s,dual):
    gap = r-s
    i = gap-int(dual)
    M = np.zeros((s//2+1,(r-int(dual))//2+1),dtype=np.int64)
    for a in range(M.shape[0]):
        for j in range(i//2+1):
            M[a,a+j] = (-1)**(gap+1+j)*comb(i-j,j)
    return M

class Engine:
    def __init__(self,n,E):
        self.n,self.E,self.q,self.top = n,E,len(E),(1<<n)-1
        self.I,self.tree,self.mf,self.f0,self.poss,self.sub = [],[],[],[],[],[]
        N = 1<<len(E)
        ok = np.ones(N,dtype=bool)
        for mask in range(1,N):
            par = list(range(n))
            def root(x):
                while par[x] != x:
                    x = par[x]
                return x
            m = mask
            while m:
                z = m&-m
                a,b = E[z.bit_length()-1]
                a,b = root(a),root(b)
                if a == b:
                    ok[mask] = False
                    break
                par[a] = b
                m ^= z
        card = np.array([v.bit_count() for v in range(N)])
        for u in range(1<<n):
            I = tuple(i for i,(a,b) in enumerate(E) if u>>a&1 and u>>b&1)
            self.I.append(I)
            blocks = [1<<i for i in range(n) if u>>i&1]
            for i in I:
                a,b = E[i]
                A = next(x for x in blocks if x>>a&1)
                B = next(x for x in blocks if x>>b&1)
                if A != B:
                    blocks.remove(A); blocks.remove(B); blocks.append(A|B)
            poss = all(c.bit_count()>1 for c in blocks)
            self.poss.append(poss)
            trees = []
            for c in blocks:
                J = tuple(i for i in I if c>>E[i][0]&1)
                if len(J) == c.bit_count()-1:
                    trees.append(J)
            self.tree.append(trees)
            mf = u.bit_count()-len(blocks)
            self.mf.append(mf)
            masks = np.array([0],dtype=np.int64)
            for i in I:
                masks = (masks[:,None]+np.array([0,1<<i])).ravel()
            good = np.flatnonzero(ok[masks])
            self.f0.append((good,card[masks[good]]))
            sub = []
            if u and poss:
                w = (u-1)&u
                while True:
                    if self.poss[w]:
                        sub.append((w,u^w))
                    if not w:
                        break
                    w = (w-1)&u
            self.sub.append(sub)

    def evaluate(self,fixed,dtype=np.int64):
        # fixed[i]=(base multiplicity, take first difference there).
        # Each free axis stores (evaluation at 1, evaluation at 2, difference 3-2).
        n,q,top = self.n,self.q,self.top
        free = [tuple(i for i in ids if i not in fixed) for ids in self.I]
        diff = {i for i,(m,der) in fixed.items() if der}
        active_diff = [diff.intersection(ids) for ids in self.I]
        fc = {}
        def forests(u):
            if u in fc:
                return fc[u]
            I = self.I[u]
            L = self.mf[u]+1
            g,j = self.f0[u]
            f = np.zeros((1<<len(I),L),dtype=dtype)
            f[g,j] = 1
            f = f.reshape((2,)*len(I)+(L,))
            for axis in reversed(range(len(I))):
                i = I[axis]
                v = np.moveaxis(f,axis,0)
                if i in fixed:
                    m,der = fixed[i]
                    f = v[1] if der else v[0]+m*v[1]
                else:
                    f = np.moveaxis(np.stack((v[0]+v[1],v[0]+2*v[1],v[1])),0,axis)
            fc[u] = f.reshape(-1,L)
            return fc[u]
        A = [None]*(top+1)
        for u in range(top+1):
            if not self.poss[u]:
                continue
            iu = free[u]
            exclude = []
            for J in self.tree[u]:
                if any(i in fixed and fixed[i][0]>=2 for i in J):
                    continue
                exclude.append([iu.index(i) for i in J if i not in fixed])
            if [] in exclude:
                continue
            dual = u == top
            a = u.bit_count()
            splits = []
            for w,D in self.sub[u]:
                if A[w] is None or active_diff[u] - active_diff[w] - active_diff[D]:
                    continue
                iw,id_ = free[w],free[D]
                order = id_+iw
                axes = tuple(order.index(i) for i in iu if i in order)+(len(order),)
                sl = tuple(slice(None) if i in order else slice(0,2) for i in iu)
                shape = tuple(3 if i in order else 1 for i in iu)
                splits.append((w,forests(D),len(iw),len(order),axes,sl,shape))
            outlist = []
            for k in range(self.mf[top^u]+1):
                r = a+k
                L = (r-int(dual))//2+1
                out = np.zeros((3,)*len(iu)+(L,),dtype=dtype)
                if r == 0:
                    out[0] = 1
                for j in range(k):
                    out += comb(k,j)*(outlist[j] @ gapmat(r,a+j,dual))
                for w,f,nw,ell,axes,sl,shape in splits:
                    b = w.bit_count()
                    B = np.empty((f.shape[1],3**nw,L),dtype=dtype)
                    for e in range(f.shape[1]):
                        Z = A[w][e].reshape(3**nw,-1) @ gapmat(r,b+e,dual)
                        for j in range(1,k+1):
                            Z += comb(k,j)*(A[w][e+j].reshape(3**nw,-1) @ gapmat(r,b+e+j,dual))
                        B[e] = Z
                    v = (f @ B.reshape(f.shape[1],-1)).reshape((3,)*ell+(L,))
                    out[sl] += v.transpose(axes).reshape(shape+(L,))
                for J in exclude:
                    sl = [slice(None)]*out.ndim
                    for i in J:
                        sl[i] = 0
                    out[tuple(sl)] = 0
                outlist.append(out)
            A[u] = outlist
        return A[top][0]

def full_certificate(n,kind):
    E = graph(n,kind)
    q = len(E)
    en = Engine(n,E)
    d = (n-1)//2
    # By Thm 6.2, adding copies up to three increases gamma coefficientwise:
    # at deletion the rank is preserved, and all added descent-word terms
    # contribute nonnegatively to the stable-complement gamma sums.
    upper = tuple(map(int,en.evaluate({i:(3,False) for i in range(q)},object)))
    # In a fixed orthant the forest factors are on disjoint vertex differences.
    # Their total edge degree is <= n-1, so higher mixed differences vanish.
    bound = max(upper)*(1<<min(q,n-1))
    print("start",n,kind,"all-three G",upper,"signed coefficient bound",bound,flush=True)
    assert bound < 1<<63
    fixedids = tuple(range(max(0,q-12)))
    freeids = tuple(i for i in range(q) if i not in fixedids)
    separators = {9:[(-1,1),(-1,4),(-1,32)],
                  10:[(-1,1),(-1,8),(-1,64)],
                  11:[(-3,1),(-1,2),(-1,14),(-1,64)]}[n]
    forms = [(1,0,1)]+[(a,b,(-1)**(d-j)) for j,(a,b) in enumerate(separators,1)]+[(0,1,1)]
    minall = [None]*len(forms)
    minbase = [None]*len(forms)
    negative = [0]*len(forms)
    nz = 0
    census = Counter()
    witness = None
    samples = {
        (9,"chord"): ([1,2,1,2,1,2,1,2,2,2,2,1,1],
                       (14889,3825099,60180408,130385966,23270416)),
        (10,"prism"): ([1,2,1,2,1,1,2,1,2,2,2,1,1,1,2],
                        (62505,32088143,866321196,3576814586,2117358982)),
        (10,"chord"): ([2,2,1,2,2,2,1,1,1,2,2,1,2,2],
                        (48098,24458488,662644806,2749993925,1636835701)),
        (11,"chord"): ([1,2,2,2,1,1,2,2,1,2,1,2,1,2,2],
                        (84627,86590850,3902005005,28109629947,37357253472,4698965203))
    }
    sample,want = samples[n,kind]
    checked = False
    for ds in product(range(3),repeat=len(fixedids)):
        fixed = {i:((1,False),(2,False),(2,True))[z] for i,z in zip(fixedids,ds)}
        tensor = en.evaluate(fixed)
        rows = tensor.reshape(-1,d+1)
        nonzero = np.any(rows != 0,axis=1)
        nz += int(nonzero.sum())
        isbase = 2 not in ds
        if isbase:
            base = tensor[(slice(0,2),)*len(freeids)].reshape(-1,d+1)
            for row in base:
                s = sturm(row)
                census[s] += 1
                if s[1]-s[2] != s[0] and witness is None:
                    witness = tuple(map(int,row))
        if ds == tuple(sample[i]-1 for i in fixedids):
            assert tuple(tensor[tuple(sample[i]-1 for i in freeids)]) == want
            checked = True
        mx = list(map(int,np.max(np.abs(rows),axis=0)))
        for j,(a,b,sgn) in enumerate(forms):
            weights = [sgn*a**i*b**(d-i) for i in range(d+1)]
            dt = object if sum(abs(v)*z for v,z in zip(weights,mx)) >= 1<<63 else np.int64
            weights = np.array(weights,dtype=dt)
            vals = rows @ weights
            if nonzero.any():
                v = int(vals[nonzero].min())
                minall[j] = v if minall[j] is None else min(minall[j],v)
            negative[j] += int(np.count_nonzero(vals<0))
            if isbase:
                v = int((base @ weights).min())
                minbase[j] = v if minbase[j] is None else min(minbase[j],v)
    assert checked and sum(census.values()) == 1<<q
    print("RESULT",n,kind,"edges",E,"binary Sturm",dict(census),"deficit polynomial",witness,
          "nonzero/total",(nz,3**q),"forms",forms,"nonzero minima",minall,
          "binary minima",minbase,"negative counts",negative,
          "certified all m>=1",not any(negative) and min(minbase)>0,
          "seconds",round(monotonic()-start,2),flush=True)

for job in [(10,"prism"),(10,"chord"),(11,"chord")]:
    if monotonic()-start > 185:
        break
    full_certificate(*job)
```
