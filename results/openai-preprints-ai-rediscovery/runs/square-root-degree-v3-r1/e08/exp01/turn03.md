```python
from math import comb, gcd, isqrt
from functools import reduce
from itertools import combinations
from bisect import bisect_left, bisect_right
from time import monotonic
import numpy as np
import sympy as sp
from scipy.linalg import qr

# Exact branch-and-bound in the integer lattice of shell Newton sums.
# Floating-point QR chooses useful minors, but is never used for a bound.
G = {
    6: [1,15,15,5,15,3,5,15],
    7: [1,21,105,35,105,21,7,15,105,35,21],
    8: [1,28,42,28,35,84,14,4,21,140,14,84,7,28,60]
}

def small_domains(m):
    n = comb(m,2)
    edges = list(combinations(range(m),2))
    E = {e:i for i,e in enumerate(edges)}
    swaps = []
    for a in range(m-1):
        p = list(range(m))
        p[a],p[a+1] = p[a+1],p[a]
        swaps.append([1<<E[tuple(sorted((p[u],p[v])))] for u,v in edges])
    dom = {}
    for k in range(5):
        rem = {sum(1<<i for i in I) for I in combinations(range(n),k)}
        bits = 1
        while rem:
            root = rem.pop()
            stack = [root]
            count = 0
            while stack:
                h = stack.pop()
                count += 1
                ii = []
                z = h
                while z:
                    b = z & -z
                    ii.append(b.bit_length()-1)
                    z -= b
                for p in swaps:
                    t = sum(p[i] for i in ii)
                    if t in rem:
                        rem.remove(t)
                        stack.append(t)
            bits |= bits << count
        dom[k] = dom[n-k] = [i for i in range(comb(n,k)+1) if bits>>i & 1]
    return dom

def ceildiv(a,b):
    return -((-a)//b)

def search(m,D,dom,sec):
    n = comb(m,2)
    N = [comb(n,k) for k in range(n+1)]
    w = [n+1-2*k for k in range(n+1)]
    U = sum(x*abs(y) for x,y in zip(N,w))
    T = isqrt(D << (2*n))+1
    budget = U-T
    B = []
    for j in range(D+1):
        gj = G[m][min(j,n-j)]
        row = [gj*comb(n-j,k-j) if k>=j else 0 for k in range(n+1)]
        B.append(row+[sum(x*y for x,y in zip(w,row))])
    lo = [max(0,t-budget//(2*a)) if a>0 else 0 for t,a in zip(N,w)]
    hi = [min(t,budget//(-2*a)) if a<0 else t for t,a in zip(N,w)]
    lo.append(ceildiv(T+(1<<n),2))
    hi.append((U+(1<<n))//2)
    for k in range(n+2):
        g = reduce(gcd,(row[k] for row in B))
        lo[k],hi[k] = ceildiv(lo[k],g)*g,hi[k]//g*g
        if k in dom:
            allowed = dom[k][bisect_left(dom[k],lo[k]):bisect_right(dom[k],hi[k])]
            if not allowed:
                return "empty shell domain", k
            lo[k],hi[k] = allowed[0],allowed[-1]
        if hi[k]<lo[k]:
            return "empty lattice interval", k
    wid = [max(1,h-l) for l,h in zip(lo,hi)]
    mul = [max(1,(1<<35)//t) for t in wid]
    mat = sp.Matrix([[x*y for x,y in zip(row,mul)] for row in B])
    R = mat.lll()
    Z = [[int(x)//a for x,a in zip(row,mul)] for row in R.tolist()]
    for i in range(D+1):
        assert all(int(R[i,k])==mul[k]*Z[i][k] for k in range(n+2))

    # Each primitive projected linear form has a first nonzero coefficient j
    # in the LLL basis. Once z[j+1:] is fixed, it bounds z[j] by integer division.
    cuts = [{} for j in Z]
    def store(c,L,H):
        j = next((i for i,x in enumerate(c) if x),None)
        if j is None:
            assert L<=0<=H
            return
        c = c[j:]
        if c[0]<0:
            c = [-x for x in c]
            L,H = -H,-L
        g = reduce(gcd,c)
        key = tuple(x//g for x in c)
        L,H = ceildiv(L,g),H//g
        oldL,oldH = cuts[j].get(key,(L,H))
        cuts[j][key] = max(L,oldL),min(H,oldH)
    for k in range(n+2):
        store([row[k] for row in Z],lo[k],hi[k])

    norm = np.array(Z,dtype=float)/np.array(wid)[None,:]
    rng = np.random.default_rng(m*100+D)
    for j in range(1,D+1):
        seen = set()
        for trial in range(16):
            tilt = np.ones(n+2) if trial==0 else np.exp(rng.uniform(-1.65,1.65,n+2))
            _,_,perm = qr(norm[:j]*tilt,pivoting=True,mode='economic')
            I = tuple(sorted(map(int,perm[:j])))
            if I in seen: continue
            seen.add(I)
            A = sp.Matrix([[row[k] for k in I] for row in Z[:j]]).to_DM()
            if A.det()==0: continue
            inv,den = A.inv_den()
            V = [[int(y) for y in row] for row in inv.to_list()]
            den = int(den)
            for k in range(n+2):
                if k in I: continue
                # den * column k - columns I * V * column k vanishes
                # on every earlier basis vector.
                co = [-sum(V[h][i]*Z[i][k] for i in range(j)) for h in range(j)]
                cols = (*I,k)
                mult = co+[den]
                c = [sum(a*row[t] for a,t in zip(mult,cols)) for row in Z]
                assert not any(c[:j])
                L = sum(a*(lo[t] if a>=0 else hi[t]) for a,t in zip(mult,cols))
                H = sum(a*(hi[t] if a>=0 else lo[t]) for a,t in zip(mult,cols))
                store(c,L,H)

    # Narrowest strips first. Retaining fewer strips only enlarges the search.
    cuts = [sorted(d.items(),key=lambda item:(item[1][1]-item[1][0])/item[0][0])[:100]
            for d in cuts]
    z = [0]*(D+1)
    nodes = [0]*(D+1)
    leaves = 0
    hits = 0
    example = None
    deadline = monotonic()+sec
    def visit(j):
        nonlocal leaves,hits,example
        if j<0:
            leaves+=1
            L = [sum(x*row[k] for x,row in zip(z,Z)) for k in range(n+2)]
            if not all(l<=v<=h for l,v,h in zip(lo,L,hi)): return
            if any(bisect_left(a,L[k])==len(a) or a[bisect_left(a,L[k])]!=L[k]
                   for k,a in dom.items()): return
            hits+=1
            if example is None: example=L
            return
        nodes[j]+=1
        if nodes[j]%256==0 and monotonic()>deadline: raise TimeoutError
        l=u=None
        suffix = z[j+1:]
        for (c,(a,b)) in cuts[j]:
            y = sum(t*x for t,x in zip(c[1:],suffix))
            ll,uu = ceildiv(a-y,c[0]),(b-y)//c[0]
            l = ll if l is None else max(l,ll)
            u = uu if u is None else min(u,uu)
            if l>u: return
        assert l is not None
        for x in range(l,u+1):
            z[j]=x
            visit(j-1)
            if hits>=3: raise StopIteration
    status = "exhausted"
    try: visit(D)
    except TimeoutError: status="budget reached"
    except StopIteration: status="three relaxation witnesses"
    return status, sum(nodes), leaves, hits, example

for m,degs in [(7,[11,13]),(8,[1,3,5,7,9,11,13,15,17])]:
    dom = small_domains(m)
    for D in degs:
        t=monotonic()
        print(m,D,search(m,D,dom,15),"seconds",round(monotonic()-t,2),flush=True)
```
