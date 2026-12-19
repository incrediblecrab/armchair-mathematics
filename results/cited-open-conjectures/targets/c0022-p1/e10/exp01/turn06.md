```python
from collections import Counter
from itertools import permutations
import numpy as np
import sympy as sp

# Primitive parabolic actions of almost-simple groups, including actions
# that become primitive only after adjoining a diagram automorphism.
def coxeter(kind, r):
    if kind == "I":
        gens = [tuple((a-i) % r for i in range(r)) for a in (0,1)]
    else:
        n = r+1 if kind == "A" else 2*r
        def swaps(pairs):
            g = list(range(n))
            for a,b in pairs:
                g[a],g[b] = g[b],g[a]
            return tuple(g)
        if kind == "A":
            gens = [swaps([(i,i+1)]) for i in range(r)]
        else:
            first = [(0,r)] if kind == "B" else [(0,r+1),(1,r)]
            gens = [swaps(first)] + [
                swaps([(i,i+1),(i+r,i+r+1)]) for i in range(r-1)]
    ident = tuple(range(len(gens[0])))
    W = [ident]
    index = {ident:0}
    steps, parent, last, length = [],[-1],[-1],[0]
    for h,w in enumerate(W):
        row = []
        for j,s in enumerate(gens):
            v = tuple(w[i] for i in s)
            if v not in index:
                index[v] = len(W)
                W.append(v)
                parent.append(h)
                last.append(j)
                length.append(length[h]+1)
            row.append(index[v])
        steps.append(row)
    right = np.array(steps)
    inv = np.array([index[tuple(np.argsort(w))] for w in W])
    left = inv[right[inv]]
    return right,left,np.array(length),parent,last

def diagram(kind,r,char):
    n = 2 if kind == "I" else r
    one = tuple(range(n))
    yield "inner", [one]
    if kind == "A" or (kind == "B" and r==2 and char==2) or (
            kind == "I" and r==6 and char==3):
        yield "reversal", [one,one[::-1]]
    if kind == "D":
        tips = [0,1,3]
        autos = []
        for im in permutations(tips):
            a = list(one)
            for i,j in zip(tips,im):
                a[i] = j
            autos.append(tuple(a))
        for a in autos:
            if a != one and all(a[a[i]] == i for i in one):
                yield "swap"+str(a),[one,a]
        cyclic = [a for a in autos if a == one or any(a[a[i]] != i for i in one)]
        yield "triality",cyclic
        yield "full-triality",autos

def geometry(W, J, autos):
    right,left,length,parent,last = W
    N,nodes = right.shape
    autoW = []
    for a in autos:
        perm = np.zeros(N,dtype=np.int32)
        for v in range(1,N):
            perm[v] = right[perm[parent[v]],a[last[v]]]
        assert len(set(perm)) == N
        autoW.append(perm)
    gen = [t[:,j] for j in J for t in (left,right)] + autoW[1:]
    labels = np.full(N,-1,dtype=np.int32)
    reps = []
    for v in range(N):
        if labels[v] != -1:
            continue
        h = len(reps)
        reps.append(v)
        queue = [v]
        labels[v] = h
        for w in queue:
            for t in gen:
                z = t[w]
                if labels[z] < 0:
                    labels[z] = h
                    queue.append(z)
    minimal = np.ones(N,dtype=bool)
    for j in J:
        minimal &= length[right[:,j]] > length
    return labels,reps,minimal

def quotient(W, geo, q, n):
    right,left,length,parent,last = W
    labels,reps,minimal = geo
    r,N = len(reps),len(labels)
    move,stay = [],[]
    for s,k in enumerate(q):
        asc = length[right[:,s]] > length
        move.append(np.where(asc,k,1))
        stay.append(np.where(asc,0,k-1))
    # A gallery of a fixed reduced type is unique for any pair of chambers
    # at that Weyl distance. In each target residue the nearest chamber to
    # the source chamber is unique: count only minimal right coset reps.
    needed = set(map(int,np.flatnonzero(minimal)))
    for v in sorted(needed,reverse=True):
        while v:
            v = parent[v]
            needed.add(v)
    children = [[] for _ in range(N)]
    for v in needed-{0}:
        children[parent[v]].append(v)
    Q = np.zeros((r,r,r),dtype=np.int64)
    rows = np.arange(r)[:,None]
    def visit(v,distribution):
        if minimal[v]:
            np.add.at(Q[labels[v]], (rows,labels[None,:]), distribution)
        for w in children[v]:
            s = last[w]
            t = right[:,s]
            nxt = distribution[:,t]*move[s][t] + distribution*stay[s]
            visit(w,nxt)
    unit = np.zeros((r,N),dtype=np.int64)
    unit[np.arange(r),reps] = 1
    visit(0,unit)
    sizes = Q[:,0,:].sum(axis=1)
    assert np.array_equal(Q[:,0,:],np.diag(sizes)) and sizes.sum() == n
    assert np.all(Q.sum(axis=2) == sizes[:,None]) and np.all(sizes>0)
    return Q,sizes

def layers(M):
    seen = np.zeros(len(M),dtype=bool)
    L = []
    front = np.array([0])
    while len(front):
        seen[front] = True
        L.append(front)
        front = np.flatnonzero(M[front].any(axis=0) & ~seen)
    assert seen.all(), "disconnected orbital: check primitivity assumption"
    return L

def intersection(M,L):
    b,c = [],[]
    for i,lev in enumerate(L):
        for j,acc in ((i-1,c),(i+1,b)):
            if 0 <= j < len(L):
                vals = M[np.ix_(lev,L[j])].sum(axis=1)
                if np.any(vals != vals[0]):
                    return None
                acc.append(int(vals[0]))
    return tuple(b),tuple(c)

def certificate(arr):
    b,c = arr
    d,k = len(b),b[0]
    b,c = (*b,0),(0,*c)
    a = [k-b[i]-c[i] for i in range(d+1)]
    x = sp.Symbol("x")
    X = sp.Poly(x,x,domain=sp.QQ)
    one = X**0
    prev,P = one,X-a[0]
    for j in range(1,d+1):
        prev,P = P,(X-a[j])*P-b[j-1]*c[j]*prev
    iso = P.intervals(eps=sp.Rational(1,10000))
    assert len(iso)==d+1 and iso[-1][0]==(k,k)
    lo,hi = iso[-2][0]
    u = [one,X.mul_ground(sp.Rational(1,k))]
    for j in range(1,d):
        u.append(((X-a[j])*u[j]-c[j]*u[j-1]).mul_ground(sp.Rational(1,b[j])))
    def sign(q):
        if lo==hi:
            return int(sp.sign(q.eval(lo)))
        if q.is_zero or P.gcd(q).count_roots(lo,hi):
            return 0
        l,h = lo,hi
        while q.count_roots(l,h):
            l,h = P.refine_root(l,h,steps=4)
        return int(sp.sign(q.eval((l+h)/2)))
    tests = [(i,tuple(sign(i*i*(one-u[e])-e*e*(one-u[i])) for e in (d-1,d)))
             for i in range(d//2+1,d-1)]
    root = lo if lo==hi else sp.CRootOf(P.as_expr(),d-1)
    # Represent scores as rational functions at the isolated root.
    scores = tuple(sp.cancel(i*i*(1-u[1].as_expr())/(1-u[i].as_expr())).subs(x,root)
                   for i in range(d//2+1,d+1))
    return sp.factor(P.as_expr()),(lo,hi),scores,tests

def screen(Q,sizes):
    r = len(Q)
    assert np.all((Q[:,:,0] > 0).sum(axis=1)==1)
    rev = Q[:,:,0].argmax(axis=1)
    assert np.array_equal(rev[rev],np.arange(r))
    live,good = [],[]
    hist,multi = Counter(),Counter()
    for j in range(1,r):
        t = int(rev[j])
        if t < j:
            continue
        M = Q[j] if j==t else Q[j]+Q[t]
        assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
        L = layers(M)
        d = len(L)-1
        hist[d] += 1
        if d >= 5:
            rel = tuple(sorted({j,t}))
            live.append((rel,M))
            arr = intersection(M,L)
            if arr:
                good.append(((rel,),arr))
    def extend(start,M,names):
        for z in range(start,len(live)):
            rel,extra = live[z]
            both = M+extra
            L = layers(both)
            d = len(L)-1
            multi[d] += 1
            if d >= 5:
                arr = intersection(both,L)
                if arr:
                    good.append((names+(rel,),arr))
                extend(z+1,both,names+(rel,))
    for z,(rel,M) in enumerate(live):
        extend(z+1,M,(rel,))
    return hist,multi,good

tot = Counter()
certs = {}
field_sizes = [(q,next(iter(sp.factorint(q)))) for q in range(2,65)
               if len(sp.factorint(q))==1]
for kind,r in ([("A",j) for j in range(2,6)]+[("B",j) for j in range(2,5)]
               +[("D",4),("I",6),("I",8)]):
    W = coxeter(kind,r)
    right,left,length,parent,last = W
    N,s = right.shape
    cache = {}
    local = Counter()
    for q,p in field_sizes:
        if kind=="B":
            models = [("split B/C",[q]*s),("minus orthogonal",[q*q]+[q]*(s-1)),
                      ("even unitary",[q]+[q*q]*(s-1)),
                      ("odd unitary",[q**3]+[q*q]*(s-1))]
        elif kind=="I" and r==8:
            if p!=2 or int(sp.factorint(q)[2])%2!=1:
                continue
            models = [("Ree octagon",[q*q,q])]
        elif kind=="I":
            models = [("split G2",[q,q]),("triality hexagon",[q**3,q])]
        else:
            models = [(kind+str(r),[q]*s)]
        for model,weights in models:
            wt = [1]*N
            for v in range(1,N):
                wt[v] = wt[parent[v]]*weights[last[v]]
            for aname,autos in diagram(kind,r,p):
                if not all(weights[a[j]]==weights[j] for a in autos for j in range(s)):
                    continue
                # A parabolic extended by these automorphisms is maximal
                # when the deleted nodes are one diagram-group orbit.
                deletions = sorted({tuple(sorted({a[j] for a in autos})) for j in range(s)})
                for deleted in deletions:
                    if len(deleted)==1 and len(autos)>1:
                        continue  # all these unions are covered by the inner action
                    J = tuple(j for j in range(s) if j not in deleted)
                    key = (J,tuple(autos))
                    if key not in cache:
                        cache[key] = geometry(W,J,autos)
                    geo = cache[key]
                    rank = len(geo[1])
                    if rank < 6:
                        continue
                    n = sum(wt[v] for v in np.flatnonzero(geo[2]))
                    if not 257 <= n <= 4095:
                        continue
                    Q,sizes = quotient(W,geo,weights,n)
                    hist,multi,good = screen(Q,sizes)
                    stats = dict(actions=1,singles=sum(hist.values()),multi=sum(multi.values()),
                                 covered=(1<<sum(hist.values()))-1,
                                 d_ge5=sum(v for d,v in (hist+multi).items() if d>=5),
                                 DR=len(good))
                    local.update(stats)
                    tot.update(stats)
                    label = (model,q,aname,"deleted",deleted,n,rank)
                    print(label,"single d",dict(sorted(hist.items())),
                          "multi visited",dict(sorted(multi.items())),"DR",len(good),flush=True)
                    def word(h):
                        v = geo[1][h]
                        letters = []
                        while v:
                            letters.append(last[v])
                            v = parent[v]
                        return tuple(reversed(letters))
                    for rels,arr in good:
                        if arr not in certs:
                            certs[arr] = certificate(arr)
                        print("  orbital Weyl words",
                              tuple(tuple(word(j) for j in rel) for rel in rels),
                              "array",arr,"charpoly,theta interval,R,signs",certs[arr],flush=True)
    print("family",kind,r,dict(local),flush=True)
print("totals (labelled actions)",dict(tot),"distinct DR arrays",len(certs),flush=True)
```
