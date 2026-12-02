```python
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import comb, gcd
import time
import numpy as np

# Exhaust r=3 with layer sizes (2,a,b). Fix the middle bipartite graph H
# up to independent permutations of its parts, then vary ALL endpoint arcs.
# A mask 1,2,3 means adjacency to the first, second, or both root-layer vertices.
start = time.monotonic()

@lru_cache(None)
def endpoint(n):
    M = np.array(list(product((1,2,3), repeat=n)))
    w = 1 << np.arange(n)
    only0, only1 = (M==1) @ w, (M==2) @ w
    return M, only0, only1

def middles(a,b):
    masks = range(1,1<<a)
    actions = [[sum(1<<p[i] for i in range(a) if m>>i&1)
                for m in range(1<<a)] for p in permutations(range(a))]
    for H in combinations_with_replacement(masks,b):
        if np.bitwise_or.reduce(H) != (1<<a)-1:
            continue
        if all(tuple(sorted(row[m] for m in H)) >= H for row in actions):
            yield H

@lru_cache(None)
def grid(a,k,h):
    # Shift all heights by k after normalizing the smaller A coordinate to 0.
    # B and C heights now lie in [0,k+h]. B above k needs a high-only
    # predecessor, and C below h needs a low-only successor.
    X = np.indices((k+h+1,)*a, dtype=np.int16).reshape(a,-1)
    J = (X.T>k) @ (1<<np.arange(a))
    order = np.argsort(J,kind="stable")
    J = J[order]
    at = np.r_[0,np.flatnonzero(J[1:]!=J[:-1])+1]
    X = X[:,order]
    cap = np.empty((1<<a,len(order)),dtype=np.int16)
    for m in range(1,1<<a):
        cap[m] = X[[i for i in range(a) if m>>i&1]].min(axis=0)
    return cap, at, J[at]

def counts(a,H,k):
    b = len(H)
    _,P0,P1 = endpoint(a)
    _,Q0,Q1 = endpoint(b)
    cap,_,_ = grid(a,k,0)
    base = int((1+cap[list(H)]).prod(axis=0,dtype=np.int64).sum())
    L = np.full((len(P0),len(Q0)),base,dtype=np.int64)
    for h in range(1,k+1):
        cap,at,keys = grid(a,k,h)
        # Row W allows precisely the C vertices in W to use heights below h.
        # Integrate each C coordinate out independently given the B heights.
        F = np.ones((1,cap.shape[1]),dtype=np.int64)
        for m in H:
            f = 1+cap[m]
            F = np.concatenate((F*np.maximum(0,f-h), F*f))
        Z = np.zeros((1<<b,1<<a),dtype=np.int64)
        Z[:,keys] = np.add.reduceat(F,at,axis=1)
        for i in range(a):
            j = np.array([m for m in range(1<<a) if m>>i&1])
            Z[:,j] += Z[:,j^(1<<i)]
        Z = Z.T
        L += Z[P1[:,None],Q0] + Z[P0[:,None],Q1]
    return L

@lru_cache(None)
def negative_rooted(g):
    def trim(p):
        while p and not p[-1]:
            p.pop()
        if p:
            d = gcd(*p)
            if d>1:
                return [x//d for x in p]
        return p
    f = trim(list(g))
    if len(f)<=2:
        return True
    seq = [f,trim([i*f[i] for i in range(1,len(f))])]
    while True:
        a,b = seq[-2:]
        a = a[:]
        while len(a)>=len(b):
            shift = len(a)-len(b)
            c = a[-1] if b[-1]>0 else -a[-1]
            a = [abs(b[-1])*x for x in a]
            for j,y in enumerate(b):
                a[shift+j] -= c*y
            a = trim(a)
        if not a:
            break
        seq.append([-x for x in a])
    def changes(v):
        z=[x>0 for x in v if x]
        return sum(x!=y for x,y in zip(z,z[1:]))
    roots=changes([(-1)**(len(p)-1)*p[-1] for p in seq])-changes([p[0] for p in seq])
    return roots==len(f)-len(seq[-1])

def independent(I,H,O,k):
    a,b=len(I),len(O)
    n=2+a+b
    E=[(i,2+j,0) for j,m in enumerate(I) for i in range(2) if m>>i&1]
    E += [(2+i,2+a+j,0) for j,m in enumerate(H) for i in range(a) if m>>i&1]
    E += [(2+a+j,i,k) for j,m in enumerate(O) for i in range(2) if m>>i&1]
    def branch(lo,hi):
        while True:
            changed=False
            for u,v,w in E:
                if hi[u]+w<hi[v]:
                    hi[v]=hi[u]+w
                    changed=True
                if lo[v]-w>lo[u]:
                    lo[u]=lo[v]-w
                    changed=True
                if hi[v]<lo[v] or hi[u]<lo[u]:
                    return 0
            if not changed:
                break
        S=[v for v in range(n) if lo[v]<hi[v]]
        if not S:
            return 1
        v=min(S,key=lambda i:hi[i]-lo[i])
        total=0
        for z in range(lo[v],hi[v]+1):
            l,u=lo[:],hi[:]
            l[v]=u[v]=z
            total+=branch(l,u)
        return total
    return branch([0]+[-n*k]*(n-1),[0]+[n*k]*(n-1))

eu={2:(1,),3:(1,2),4:(1,8),5:(1,22,16)}
for a,b in [(2,2),(2,3),(2,4),(2,5),(3,3),(3,4),(3,5),(4,4),(4,5)]:
    A,P0,P1=endpoint(a)
    B,Q0,Q1=endpoint(b)
    n=2+a+b
    s=n-3
    K=s//2
    dense=list(map(int,np.convolve(eu[a],eu[b])))
    dense += [0]*(K+1-len(dense))
    hist=Counter()
    st=Counter()
    mins=None
    examples={}
    finished=True
    for H in middles(a,b):
        if time.monotonic()-start>235:
            finished=False
            break
        st['middle_graphs']+=1
        reach=np.array([sum(1<<j for j,m in enumerate(H) if p&m)
                        for p in range(1<<a)])
        # Strong iff both cross-directions occur after one lap on the 2 A vertices.
        ok=((reach[((1<<a)-1)^P1][:,None] & (((1<<b)-1)^Q0))!=0) & (
            (reach[((1<<a)-1)^P0][:,None] & (((1<<b)-1)^Q1))!=0)
        if not ok.any():
            continue
        L=[np.ones(ok.shape,dtype=np.int64)]
        for k in range(1,K+1):
            assert (2*k+1)**(1+a+b)<2**63
            L.append(counts(a,H,k))
        g=[]
        for i in range(K+1):
            bound=sum(comb(n,j)*int(L[i-j].max()) for j in range(i+1))
            bound+=sum(comb(s-2*j,i-j)*int(np.abs(v).max()) for j,v in enumerate(g))
            assert bound<2**63
            h=sum((-1)**j*comb(n,j)*L[i-j] for j in range(i+1))
            g.append(h-sum(comb(s-2*j,i-j)*v for j,v in enumerate(g)))
        def witness(i,j):
            return (A[i].tolist(),H,B[j].tolist(),[int(x[i,j]) for x in L],
                    tuple(int(x[i,j]) for x in g))
        if a==2 and b==3 and st['middle_graphs']<=3:
            i,j=np.argwhere(ok)[len(np.argwhere(ok))//2]
            w=witness(i,j)
            assert w[3]==[independent(*w[:3],k) for k in range(K+1)]
        neg=ok & np.logical_or.reduce([v<0 for v in g])
        if neg.any():
            w=witness(*np.argwhere(neg)[0])
            print("NEGATIVE",(2,a,b),w,"independent",
                  [independent(*w[:3],k) for k in range(K+1)],flush=True)
            raise SystemExit
        below=ok & np.logical_or.reduce([v<d for v,d in zip(g,dense)])
        if below.any() and 'below_dense' not in examples:
            examples['below_dense']=witness(*np.argwhere(below)[0])
        st['below_dense']+=int(below.sum())
        vals=np.stack([v[ok] for v in g],axis=1)
        st['strong']+=len(vals)
        st['zero_top']+=int((vals[:,-1]==0).sum())
        st['zero_nontop_i>0']+=int((vals[:,1:-1]==0).sum())
        m=vals.min(axis=0)
        mins=m if mins is None else np.minimum(mins,m)
        rows,mult=np.unique(vals,axis=0,return_counts=True)
        for row,q in zip(rows.tolist(),mult.tolist()):
            t=tuple(row)
            hist[t]+=q
            if not negative_rooted(t):
                st['nonreal']+=q
                if 'nonreal' not in examples:
                    mask=ok & np.logical_and.reduce([v==z for v,z in zip(g,t)])
                    examples['nonreal']=witness(*np.argwhere(mask)[0])
        if H==((1<<a)-1,)*b:
            assert [int(v[-1,-1]) for v in g]==dense
    print((2,a,b),"complete",finished,dict(st),"distinct_gamma",len(hist),
          "minima",None if mins is None else mins.tolist(),"dense",dense,
          "examples",examples,flush=True)
    if not finished:
        break
```
