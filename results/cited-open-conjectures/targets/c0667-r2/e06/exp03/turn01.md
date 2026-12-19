```python
from itertools import groupby
import numpy as np

def runs(rows):
    return [(v, ns[0], ns[-1]) for v, group in groupby(rows, key=lambda x:x[1])
            for ns in [[n for n,_ in group]]]

degree_test = []
best_k = []
for n in range(35,175):
    power,k = max(((k-1)**(n-2*k-2),k) for k in range(3,(n-2)//2+1))
    rhs = (32*n)**2 * 6**(n-8)
    degree_test.append((n,power >= rhs))
    best_k.append((n,k))
print("Degree exclusion (inclusive):", runs(degree_test))
for i in range(1,len(degree_test)):
    if degree_test[i][1] != degree_test[i-1][1]:
        for n,_ in degree_test[i-1:i+1]:
            k = dict(best_k)[n]
            print("Boundary n,k,exponent:", n,k,n-2*k-2, flush=True)

# ID zero is an empty child, not a vertex. All other IDs are planted trees.
by = [[0]]
children = [(0,0)]
shape = [None]
marked = [False]       # contains a degree-three vertex, counting its parent edge
external = [False]     # contains a fork witness if there is an exterior mark
internal = [False]     # contains a fork witness without relying on an exterior mark
for s in range(1,14):
    ids = []
    for i in range((s-1)//2+1):
        j = s-1-i
        for a in by[i]:
            for b in by[j]:
                if i == j and a > b:
                    continue
                two = bool(a and b)
                ids.append(len(children))
                children.append((a,b))
                shape.append(tuple(shape[v] for v in (a,b) if v))
                marked.append(two or marked[a] or marked[b])
                external.append(external[a] or external[b] or (marked[a] and marked[b]))
                internal.append(internal[a] or internal[b] or
                                (two and (external[a] or external[b])))
    by.append(ids)
M,X,I = map(np.array,(marked,external,internal))
left,right = np.array(children,dtype=np.int32).T
by = [np.array(ids,dtype=np.int32) for ids in by]
print("Planted counts:", [len(q) for q in by[1:]], flush=True)

def compile_inertia(tree):
    ids,ops = {},[]
    def visit(v):
        if v not in ids:
            op = tuple(visit(w) for w in v)
            ids[v] = len(ops)
            ops.append(op)
        return ids[v]
    visit(tree)
    def count(t,d):
        P,Q,V = [],[],[]
        dd = d*d
        for op in ops:
            p,q,v = t,1,0
            for j in op:
                p,q = p*P[j]-dd*q*Q[j], q*P[j]
                v += V[j]
            assert p and q
            P.append(p)
            Q.append(q)
            V.append(v + ((p<0) != (q<0)))
        return V[-1]
    return count

def full(a,b,c):
    return tuple(shape[h] for h in (a,b,c) if h)

# Grid x_j = 1 + j/1024 + 1/8192. At every such noninteger
# rational shift, all nonempty subtree determinants are nonzero.
D,step,J = 8192,8,2048
U = 1<<28
ts = D+1+step*np.arange(J+1,dtype=np.int64)
units = ts*(U//D)
H = np.empty((J+1,len(children)), dtype=np.int64)
N = np.empty(H.shape, dtype=np.int8)
ops = children[1:]
def gridrow(row,t):
    p,q,v,h = [1],[0],[0],[0]
    for a,b in ops:
        z = p[a]*p[b]
        u = t*z-D*D*(q[a]*p[b]+q[b]*p[a])
        p.append(u)
        q.append(z)
        v.append(v[a]+v[b]+((u<0)!=(z<0)))
        h.append((U*D*z)//u)
    assert max(h) < 1<<60 and min(h) > -(1<<60)
    H[row] = h
    N[row] = v
for j,t in enumerate(ts):
    gridrow(j,int(t))

def counts(j,a,b,c):
    # H stores *floors* of exact scaled diagonal resolvents, not floats.
    v = N[j,a]+N[j,b]+N[j,c]
    z = units[j]-H[j,a]-H[j,b]-H[j,c]
    out = v+(z<=0)
    for i in np.flatnonzero((z>0)&(z<3)):
        jj = int(j if np.isscalar(j) else j[i])
        out[i] = compile_inertia(full(a[i],b[i],c[i]))(int(ts[jj]),D)
    return out

def triples(i,j,k):
    ni,nj,nk = len(by[i]),len(by[j]),len(by[k])
    end = ni*nj*nk
    for start in range(0,end,49152):
        ind = np.arange(start,min(start+49152,end),dtype=np.int64)
        a,b,c = by[i][ind//(nj*nk)],by[j][ind//nk%nj],by[k][ind%nk]
        ok = np.ones(len(a),dtype=bool)
        if i==j: ok &= a<=b
        if j==k: ok &= b<=c
        yield a[ok],b[ok],c[ok]

F = 1<<48
def gap(tree,n):
    count = compile_inertia(tree)
    def bracket(rank):
        lo,hi = -n*F//2,n*F//2
        while hi-lo>1:
            m = (lo+hi)//2
            if count(2*m+1,F)>=rank:
                lo=m
            else:
                hi=m
        return 2*lo+1
    r,b = bracket(1),bracket(2)
    return r-b-2,r-b+2,r,b

def edges(tree):
    out = []
    def visit(v,i):
        for w in v:
            j = len(out)+1
            out.append((i,j))
            visit(w,j)
    visit(tree,0)
    return out

def census(n):
    md = J+2
    keep = {}
    totals,forks = [0,0],[0,0]
    def batch(a,b,c,edge):
        nonlocal md
        totals[edge] += len(a)
        three = (a!=0)&(b!=0)&(c!=0)
        yes = (I[a]|I[b]|I[c]|(three&M[a]&M[b]&M[c])|
               (X[a]&(three|M[b]|M[c]))|(X[b]&(three|M[a]|M[c]))|
               (X[c]&(three|M[a]|M[b])))
        a,b,c = a[yes],b[yes],c[yes]
        forks[edge] += len(a)
        if not len(a): return
        assert np.all(counts(0,a,b,c)>=2) and np.all(counts(J,a,b,c)==0)
        def bracket(rank):
            lo = np.zeros(len(a),dtype=np.int32)
            hi = np.full_like(lo,J)
            for _ in range(11):
                m = (hi+lo)//2
                good = counts(m,a,b,c)>=rank
                lo,hi = np.where(good,m,lo),np.where(good,hi,m)
            return lo
        diff = bracket(1)-bracket(2)
        md = min(md,int(diff.min()))
        for d in list(keep):
            if d>md+1: del keep[d]
        for d in (md,md+1):
            ix = np.flatnonzero(diff==d)
            if len(ix):
                keep.setdefault(d,[]).extend(zip(a[ix].tolist(),b[ix].tolist(),c[ix].tolist()))
    cap = (n-1)//2
    for i in range((n-1)//3+1):
        for j in range(i,(n-1-i)//2+1):
            k = n-1-i-j
            if k<=cap:
                for a,b,c in triples(i,j,k):
                    batch(a,b,c,0)
    if n%2==0:
        for _,a,b in triples(0,n//2,n//2):
            batch(a,left[b],right[b],1)

    # Every grid difference d gives a strict gap enclosure (d-1,d+1)/1024.
    # A tree with d >= md+2 therefore cannot attain the sector minimum.
    refined = sorted((gap(full(*v),n),v) for vs in keep.values() for v in vs)
    top = refined[0][0]
    tied = [(g,v) for g,v in refined if g[0]<top[1]]
    print("n; vertex/edge totals; vertex/edge forks; md; refined:",n,totals,forks,md,len(refined))
    print("Fork winner enclosures (Fg lower,upper; F*lambda1,2 lower numerators, width 2); edges:")
    for g,v in tied[:4]:
        print(g,edges(full(*v)))
    print("Possibly tied winners:",len(tied))
    def comet(k):
        ell=n-2*k
        tree=((),)*k
        for _ in range(ell-2): tree=(tree,)
        return ((),)*k+(tree,)
    comets=sorted((gap(comet(k),n),k) for k in range((n-2)//2+1))
    assert comets[0][0][1] < comets[1][0][0]
    cg,k=comets[0]
    print("Best comet k, enclosure:",k,cg,"next:",comets[1])
    print("Floor of million times ratio, lower and upper:",
          10**6*top[0]//cg[1],10**6*top[1]//cg[0],flush=True)

for n in (24,25,26):
    census(n)
```
