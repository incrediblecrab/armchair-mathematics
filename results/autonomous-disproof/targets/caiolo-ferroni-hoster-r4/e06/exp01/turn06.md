```python
from collections import Counter
from functools import reduce
from itertools import product
from math import comb, gcd, prod
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()

def graph(n, kind):
    if kind == "prism":
        h = n//2
        es = [(s+i,s+(i+1)%h) for s in (0,h) for i in range(h)]
        es += [(i,h+i) for i in range(h)]
    else:
        es = [(i,(i+1)%n) for i in range(n)]
        es += [(0,2),(1,n//2),(2,n-2),(0,n//2+1)]
    return sorted({tuple(sorted(e)) for e in es})

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if a:
        g = abs(reduce(gcd,a))
        return [v//g for v in a]
    return a

def sturm(g):
    P = primitive(list(map(int,g)))
    seq = [P,primitive([i*P[i] for i in range(1,len(P))])]
    while seq[-1]:
        a,b = seq[-2][:],seq[-1]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            c = a[-1] if b[-1]>0 else -a[-1]
            a = [abs(b[-1])*x for x in a]
            for i,y in enumerate(b):
                a[shift+i] -= c*y
            a = primitive(a)
        seq.append([-x for x in a])
    seq.pop()
    if len(seq[-1]) > 1:
        Q = sp.Poly.from_list(P[::-1],sp.Symbol("t")).sqf_part()
        return sturm(Q.all_coeffs()[::-1])
    def changes(v):
        signs = [z>0 for z in v if z]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return len(P)-1,changes([(-1)**(len(s)-1)*s[-1] for s in seq]),changes([s[0] for s in seq])

def run(n,kind,p):
    E = graph(n,kind)
    q, top, d = len(E),(1<<n)-1,(n-1)//2
    free = tuple(range(p))
    back = tuple(5 if i%7==3 else 2 if i%3==1 else 1 for i in range(q))
    maxm = [3 if i in free else back[i] for i in range(q)]
    print("START",n,kind,"free edges",E[:p],"fixed multiplicities",back[p:],flush=True)
    # gamma coefficients are sums of disjoint flag-h classes, bounded by
    # maximal flags, each determined by its ordered sequence of cover labels.
    bits = (sum(maxm)**n).bit_length()+1
    X = 1<<bits
    P = [1,1]
    for j in range(2,n+1):
        P.append(P[-1]-X*P[-2])
    gapA = [0]+[(-1)**(j+1)*P[j] for j in range(1,n+1)]
    gapG = [0]+[(-1)**(j+1)*P[j-1] for j in range(1,n+1)]
    # Only the small forest tensors use int64; flag sums use Python integers.
    assert prod(1+x for x in maxm) < 1<<62
    adj = [[] for _ in range(n)]
    for i,(a,b) in enumerate(E):
        adj[a].append((b,i))
        adj[b].append((a,i))
    ok = np.ones((2,)*q,dtype=bool)
    def walk(v,path,ids):
        for w,i in adj[v]:
            if w==path[0] and len(path)>=3 and path[1]<v:
                S = set(ids+[i])
                ok[tuple(1 if j in S else slice(None) for j in range(q))] = False
            elif w>path[0] and w not in path:
                walk(w,path+[w],ids+[i])
    for v in range(n):
        walk(v,[v],[])
    pop = np.array([0],dtype=np.uint8)
    for _ in E:
        pop = np.concatenate((pop,pop+1))

    I, ax, mf, invalid, bysize = [], [], [], [], [[] for _ in range(n+1)]
    for u in range(top+1):
        ids = tuple(i for i,(a,b) in enumerate(E) if u>>a&1 and u>>b&1)
        I.append(ids)
        iu = tuple(i for i in ids if i in free)
        ax.append(iu)
        blocks = [1<<j for j in range(n) if u>>j&1]
        for i in ids:
            a,b = E[i]
            A = next(z for z in blocks if z>>a&1)
            B = next(z for z in blocks if z>>b&1)
            if A != B:
                blocks.remove(A); blocks.remove(B); blocks.append(A|B)
        mf.append(u.bit_count()-len(blocks))
        bad = []
        for c in blocks:
            J = [i for i in ids if c>>E[i][0]&1]
            if len(J)==c.bit_count()-1 and not any(i not in free and back[i]>=2 for i in J):
                bad.append(tuple(i for i in J if i in free))
        invalid.append(bad)
        if () not in bad:
            bysize[u.bit_count()].append(u)

    fc = {}
    def forests(u):
        if u not in fc:
            ids, L = I[u],mf[u]+1
            g = np.flatnonzero(ok[tuple(slice(None) if i in ids else 0 for i in range(q))])
            f = np.zeros((1<<len(ids),L),dtype=np.int64)
            f[g,pop[g]] = 1
            f = f.reshape((2,)*len(ids)+(L,))
            live = list(ids)
            for i in ids:
                if i not in free:
                    j = live.index(i)
                    v = np.moveaxis(f,j,0)
                    f = v[0]+back[i]*v[1]
                    live.pop(j)
            for j in range(len(live)):
                v = np.moveaxis(f,j,0)
                f = np.moveaxis(np.stack([v[0]+m*v[1] for m in (1,2,3)]),0,j)
            fc[u] = f.reshape(-1,L).astype(object)
        return fc[u]

    A = [None]*(top+1)
    choose = [[comb(k,j) for j in range(k+1)] for k in range(n+1)]
    for a,us in enumerate(bysize):
        if not us:
            continue
        if monotonic()-start>273:
            print("stopped before rank layer",a,"of",n,kind,flush=True)
            return False
        cap = max(mf[top^u] for u in us)
        gap = gapG if a==n else gapA
        cache = {}
        # Sum over the old coloops once per (lower support, upper
        # cardinality), not once per ordered pair of vertex sets.
        def transfer(w):
            if w not in cache:
                aw = A[w]
                kw = len(aw)-1
                delta = a-w.bit_count()
                ecap = min(kw,delta-1)
                B = np.empty((ecap+1,aw.shape[1],cap+1),dtype=object)
                for e in range(ecap+1):
                    for k in range(cap+1):
                        z = aw[e]*gap[delta-e+k]
                        for j in range(1,min(k,kw-e)+1):
                            z += (choose[k][j]*gap[delta-e+k-j])*aw[e+j]
                        B[e,:,k] = z
                cache[w] = B.reshape(ecap+1,-1)
            return cache[w]

        for u in us:
            iu, K = ax[u], mf[top^u]
            out = np.zeros((3,)*len(iu)+(K+1,),dtype=object)
            if not u:
                out[0] = 1
            else:
                w = (u-1)&u
                while True:
                    if A[w] is not None:
                        D = u^w
                        f = forests(D)
                        B = transfer(w)[:f.shape[1]]
                        assert len(B)==f.shape[1]
                        z = B if f.shape==(1,1) else f @ B
                        order = ax[D]+ax[w]
                        z = z.reshape((3,)*len(order)+(cap+1,))[...,:K+1]
                        perm = tuple(order.index(i) for i in iu if i in order)+(len(order),)
                        shape = tuple(3 if i in order else 1 for i in iu)+(K+1,)
                        out += z.transpose(perm).reshape(shape)
                    if not w:
                        break
                    w = (w-1)&u
            v = out.reshape(-1,K+1)
            for k in range(1,K+1):
                for j in range(k):
                    v[:,k] += (choose[k][j]*gap[k-j])*v[:,j]
            for J in invalid[u]:
                out[tuple(0 if i in J else slice(None) for i in iu)] = 0
            A[u] = v.T
        cache.clear()

    vals = np.empty((3,)*p+(d+1,),dtype=object)
    census = Counter()
    for i,h in enumerate(A[top][0]):
        g = tuple((h>>(bits*j)) & (X-1) for j in range(d+1))
        assert h == sum(v<<(bits*j) for j,v in enumerate(g)) and min(g)>0
        coord = np.unravel_index(i,(3,)*p)
        vals[coord] = g
        s = sturm(g)
        census[s] += 1
        if s[1]-s[2] != s[0]:
            print("DEFICIT",n,E,tuple(int(x)+1 for x in coord)+back[p:],g,s,flush=True)
            return False
    sample = tuple(map(int,vals[(2,)*p]))
    # At fixed strong-edge set the forest factors on successive support
    # differences involve disjoint edges. Thus the orthant is multiaffine.
    # Convert exact evaluations to coefficients in products of (m_e-2).
    for j in range(p):
        z = vals.swapaxes(0,j)
        z[2] -= z[1]
    rows = vals.reshape(-1,d+1)
    use = np.any(rows != 0,axis=1)
    base = vals[(slice(0,2),)*p].reshape(-1,d+1)
    seps = {12:[(-1,1),(-1,4),(-1,16),(-1,128)],
            13:[(-5,1),(-1,2),(-1,7),(-1,32),(-1,256)],
            14:[(-1,1),(-1,3),(-1,8),(-1,32),(-1,256)]}[n]
    forms = [(1,0,1)]+[(a,b,(-1)**(d-j)) for j,(a,b) in enumerate(seps,1)]+[(0,1,1)]
    mins,base_mins = [],[]
    for a,b,sgn in forms:
        weights = np.array([sgn*a**i*b**(d-i) for i in range(d+1)],dtype=object)
        mins.append(int((rows[use] @ weights).min()))
        base_mins.append(int((base @ weights).min()))
    print("RESULT",n,kind,"unbounded edges",p,"Sturm of all {1,2,3} points",dict(census),
          "all-free-three G",sample,"nonzero/total",(int(use.sum()),3**p),
          "separators",seps,"minima",mins,"base minima",base_mins,
          "all positive multiplicities on free edges certified",min(mins)>=0 and min(base_mins)>0,
          "elapsed",round(monotonic()-start,2),flush=True)
    return True

for n,kind,p in [(12,"prism",7),(14,"prism",6),(13,"chord",7),(12,"chord",7),(14,"chord",6)]:
    if monotonic()-start>230 or not run(n,kind,p):
        break
```
