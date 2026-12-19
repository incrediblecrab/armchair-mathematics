```python
from itertools import combinations_with_replacement
from collections import Counter
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, coo_matrix, vstack
from scipy.sparse.csgraph import dijkstra

M, D = 170532508, 1 << 22
unresolved = [9,10,14,16,17,21,22,26,28,32,38,40,43,45,50,53,54,55,
              56,57,58,59,60,61,63,64,67,68,69,73,74,75,76,77]

def sizes(k):
    a,b,c,d,i,j = k
    return np.array([16-b-d+j,d-j,b-j,j,i,a-i,c-i,14-a-c+i])

def radius(k):
    return max(k[0]+k[1], k[2]+k[3])

def keys():
    t = sorted((a,b) for a in range(5) for b in range(5-a)
               if a+b and 14-a+b in (12,14,16))
    for (a,b),(c,d) in combinations_with_replacement(t,2):
        for i in range(min(a,c)+1):
            for j in range(min(b,d)+1):
                if (a,b,c,d) != (i,j,i,j):
                    yield a,b,c,d,i,j

order = sorted(keys(), key=lambda k:(radius(k),int(np.prod(sizes(k)+1)),k))
assert len(order)==78

def instance(k):
    raw = sizes(k)
    mask = np.flatnonzero(raw)
    s = raw[mask].astype(np.int8)
    x = np.indices(tuple(s+1),dtype=np.int8).reshape(len(s),-1).T
    w = np.ones(len(x),dtype=np.int64)
    for t,d in enumerate(s):
        w *= np.array([comb(int(d),v) for v in range(d+1)])[x[:,t]]
    rank = x.sum(axis=1)
    def member(bit):
        inside = (mask & bit)!=0
        h = int(s[inside].sum())//2
        z = x[:,inside].sum(axis=1)
        return (z>=h+1) & (rank-z<=14-h)
    P,Q,R = map(member,(4,2,1))
    assert w[P].sum()==M and w.sum()==1<<30
    A,O = np.flatnonzero(~P & (Q|R)),np.flatnonzero(P & ~(Q&R))
    def bad(I,J):
        out = np.empty((len(I),len(J)),bool)
        for l in range(0,len(I),64):
            ii = I[l:l+64]
            one = np.zeros((len(ii),len(J)),np.int8)
            for t,d in enumerate(s):
                z = x[ii,t,None]+x[J,t]-d
                one += np.maximum(z,0,out=z)
            out[l:l+len(ii)] = one < np.maximum(2,rank[ii,None]+rank[J]-28)
        return out
    B,C = bad(A,O),bad(A,A)
    assert not C.diagonal().any()
    def twins(adj,wt):
        _,rep,inv = np.unique(np.packbits(adj,axis=1),axis=0,
                              return_index=True,return_inverse=True)
        inv = inv.ravel()
        agg = np.zeros(len(rep),np.int64)
        np.add.at(agg,inv,wt)
        return rep,inv,agg
    ar,ai,wa = twins(np.column_stack((B,C)),w[A])
    pr,pi,wp = twins(B.T,w[O])
    b,c = B[np.ix_(ar,pr)],C[np.ix_(ar,ar)]
    assert np.array_equal(b[ai[:,None],pi],B)
    assert np.array_equal(c[ai[:,None],ai],C)

    def verify(chosen):
        S = A[chosen[ai]]
        keep = P.copy()
        keep[O] = ~B[chosen[ai]].any(axis=0)
        keep[S] = True
        I = np.flatnonzero(keep)
        mins = [30,30]
        for l in range(0,len(I),64):
            ii = I[l:l+64]
            one = np.zeros((len(ii),len(I)),np.int8)
            for t,d in enumerate(s):
                one += np.maximum(x[ii,t,None]+x[I,t]-d,0)
            mins[0] = min(mins[0],int(one.min()))
            mins[1] = min(mins[1],int((one+30-rank[ii,None]-rank[I]).min()))
        card = int(w[I].sum())
        assert min(mins)>=2 and card>M
        print("WINNER key",k,"mask order",mask.tolist(),"sizes",s.tolist(),
              "minima",mins,"cardinality",card,"gain",card-M,flush=True)
        print("retained profiles",x[I].tolist(),flush=True)
    return b,c,wa,wp,verify

def solve(k,deadline):
    B,C,wa,wp,verify = instance(k)
    a,o = B.shape
    n = a+o
    W = np.r_[wa,wp]
    baseline = int(wp.sum())
    G = np.zeros((n,n),bool)
    G[:a,:a],G[:a,a:],G[a:,:a] = C,B,B.T
    gu,gv = np.nonzero(G)
    # Every row is an edge or a triangle in the conflict graph.
    rr = [(i,j,n) for i,j in zip(*np.nonzero(np.triu(C,1)))]
    for p in range(o):
        v = np.flatnonzero(B[:,p])
        sub = C[np.ix_(v,v)]
        i,j = np.nonzero(np.triu(sub,1))
        rr.extend(zip(v[i],v[j],np.full(len(i),a+p)))
        rr.extend((i,a+p,n) for i in v[~sub.any(axis=1)])
    triples = np.array(rr,dtype=int)
    r,t = np.nonzero(triples<n)
    allmat = csr_matrix((np.ones(len(r),np.int32),(r,triples[r,t])),
                        shape=(len(rr),n))
    active = np.zeros(len(rr),bool)
    cycles = {}
    stats = Counter()
    stack = [(np.zeros(n,np.int64),np.ones(n,np.int64),0)]

    def oddcuts(x):
        # A closed odd walk of length m gives sum_walk x <= floor(m/2)
        # for binary x, by summing its edge inequalities and rounding down.
        roots = np.flatnonzero((x>1e-7)&(x<1-1e-7))
        if not len(roots):
            return 0
        z = np.maximum(0,1-x[gu]-x[gv])
        g = csr_matrix((np.r_[z,z],(np.r_[gu,gu+n],np.r_[gv+n,gv])),
                       shape=(2*n,2*n))
        dist,pred = dijkstra(g,indices=roots,return_predecessors=True,
                             limit=1-1e-7)
        added = 0
        for ri in np.flatnonzero(dist[np.arange(len(roots)),roots+n]<1-1e-7):
            u = int(roots[ri])
            node = u+n
            walk = []
            while node!=u:
                walk.append(node%n)
                node = int(pred[ri,node])
                assert node>=0 and len(walk)<=2*n
            assert len(walk)%2 and len(walk)>=3
            assert all(G[v,walk[t-1]] for t,v in enumerate(walk))
            key = tuple(sorted(walk))
            if key not in cycles:
                cycles[key] = len(walk)//2
                added += 1
        return added

    while stack:
        lo,hi,depth = stack.pop()
        stats["nodes"] += 1
        stats["depth"] = max(stats["depth"],depth)
        odd_rounds = 0
        while True:
            left = deadline-monotonic()
            if left < 1:
                return "timeout",dict(stats)
            mat = allmat[active]
            rhs = np.ones(mat.shape[0],np.int64)
            if cycles:
                ri = np.repeat(np.arange(len(cycles)),[len(c) for c in cycles])
                ci = np.fromiter((i for c in cycles for i in c),int,len(ri))
                cm = csr_matrix((np.ones(len(ri),np.int32),(ri,ci)),
                                shape=(len(cycles),n))
                mat = vstack((mat,cm),format="csr")
                rhs = np.r_[rhs,np.fromiter(cycles.values(),np.int64)]
            sol = linprog(-W,A_ub=mat,b_ub=rhs,
                          bounds=np.column_stack((lo,hi)),method="highs-ds",
                          options={"time_limit":max(.1,left-.2)})
            stats["LPs"] += 1
            if not sol.success:
                return sol.message,dict(stats)
            # Any nonnegative integer h gives a rigorous scaled dual bound,
            # independent of solver tolerances or optimality.
            h = np.rint(D*np.maximum(0,-sol.ineqlin.marginals)).astype(np.int64)
            residual = D*W-mat.T@h
            scaled = int(rhs@h + np.maximum(residual,0)@hi
                         + np.minimum(residual,0)@lo)
            if scaled < D*(baseline+1):
                stats["certified leaves"] += 1
                break
            x = sol.x
            val = np.r_[x,0.][triples].sum(axis=1)
            bad = np.flatnonzero(~active & (val>1+1e-8))
            if len(bad):
                # Add a most violated constraint incident to each vertex.
                ids = bad[np.argsort(val[bad],kind="stable")]
                pick = np.full(n+1,-1,int)
                for col in range(3):
                    v = triples[ids,col]
                    last = np.full(n+1,-1,int)
                    last[v] = ids
                    use = (last>=0)&((pick<0)|(val[last]>val[pick]))
                    pick[use] = last[use]
                active[pick[pick>=0]] = True
                continue
            if depth<=2 and odd_rounds<6:
                odd_rounds += 1
                added = oddcuts(x)
                stats["odd cuts"] += added
                if added:
                    continue
            free = np.flatnonzero((hi>lo)&(x>1e-7)&(x<1-1e-7))
            if not len(free):
                candidate = x>.5
                assert not G[np.ix_(candidate,candidate)].any()
                if int(W[candidate].sum())>baseline:
                    verify(candidate[:a])
                    return "winner",dict(stats)
                # If a near-integral LP point did not certify the bound,
                # still branch exactly instead of treating it as a proof.
                free = np.flatnonzero(hi>lo)
                if not len(free):
                    assert int(W@hi)<=baseline
                    stats["certified leaves"] += 1
                    break
            t = free[np.argmax(W[free]*(.01+x[free]*(1-x[free])))]
            no = hi.copy()
            no[t] = 0
            stack.append((lo.copy(),no,depth+1))
            if not lo[G[t]].any():
                yes,remaining = lo.copy(),hi.copy()
                yes[t] = 1
                remaining[G[t]] = 0
                stack.append((yes,remaining,depth+1))
            break
    return "exact gain 0",dict(stats)

start = monotonic()
done,other = [],[]
for idx in unresolved:
    if monotonic()-start>270:
        break
    ans,st = solve(order[idx],min(start+275,monotonic()+22))
    print(idx,order[idx],ans,st,flush=True)
    (done if ans=="exact gain 0" else other).append(idx)
    if ans=="winner":
        break
print("new exact zero-gain orbits",done)
print("remaining indices",[i for i in unresolved if i not in done],
      "elapsed",round(monotonic()-start,1),flush=True)
```
