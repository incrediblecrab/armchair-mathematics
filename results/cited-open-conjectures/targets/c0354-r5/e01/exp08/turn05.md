```python
from functools import cache
from itertools import product
from math import comb
from time import monotonic

import networkx as nx
import numpy as np

# Certify whole infinite diagonal families, rather than sampling still larger p=q.
# Write p=q=m, n=2m+2r+1.  An integer polynomial f of degree <=d equals
# sum_j Delta^j f(M) * binom(m-M,j).  A feasible transport for each coefficient
# gives a feasible transport at every integer m>=M, on the same conflict graph.
def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

@cache
def tail(n,h):
    return sum(comb(n,j) for j in range(h+1))

def feasible(nb, w, cap):
    demand = sum(w)
    if not demand:
        return True
    spare = cap.copy()
    for i in sorted(range(len(w)),key=lambda i:len(nb[i])):
        need = w[i]
        if not need:
            continue
        for j in nb[i]:
            used = min(need,spare[j])
            spare[j] -= used
            need -= used
            if not need:
                break
        if need:
            break
    else:
        return True
    g = nx.DiGraph()
    source,sink = -1,-2
    g.add_nodes_from((source,sink))
    for j,c in enumerate(cap):
        if c:
            g.add_edge(len(w)+j,sink,capacity=c)
    for i,v in enumerate(w):
        if v:
            g.add_edge(source,i,capacity=v)
            for j in nb[i]:
                if cap[j]:
                    g.add_edge(i,len(w)+j,capacity=demand+1)
    return nx.maximum_flow_value(g,source,sink)==demand

def diagonal(r,M,mode,deadline):
    a0 = r//2
    b0 = r-a0
    ms = list(range(M,M+2*r+1))
    # Boundary trade at k=m+r, i=a0+1. A additions, D required deletions.
    A = [comb(m+2*a0,a0+1)*comb(m+2*b0-1,b0-1) for m in ms]
    D = [comb(m+2*a0,a0)*tail(m+2*b0-1,b0) for m in ms]
    num,den = (D,A) if mode=="boundary" else ([m+1 for m in ms],ms)
    dif = newton([v-u for u,v in zip(den,num)])
    assert dif[0]>0 and min(dif)>=0
    def score(m,a):
        return 2*tail(m+2*a,a)*tail(m+2*(r-a),r-a)
    opts = []
    for a in range(r+1):
        gap = newton([score(m,a0)-score(m,a) for m in ms[:r+1]])
        assert min(gap)>=0
        if not any(gap):
            opts.append(a)
        else:
            assert gap[0]>0
    assert M>=2*r
    tested = live = transports = 0
    attained = False
    for a in opts:
        b = r-a
        by_s = {}
        for u in range(2*r+2):       # k=m+u
            v = max(0,2*u-2*r-1)    # t=m+v
            for i in range(u-v+1):
                by_s.setdefault(v+2*i,[]).append((u,i))
        for s0, layers in sorted(by_s.items(),key=lambda x:abs(x[0]-2*a)):
            # Cell sizes (m+c0, c1, 1, c3, m+c4), prefix length m+s0.
            c0 = min(2*a,s0)
            c1 = 2*a-c0
            c3 = max(0,s0-2*a-1)
            c4 = 2*b-c3
            assert min(c0,c1,c3,c4)>=0
            # First two counts are OMISSIONS, last two counts are inclusions.
            # In H, h <= i and g <= u-v-i, so h+g <= r. In P, h<=a,g<=b.
            allv = [(h,j,z,f,g) for h in range(r+1) for g in range(r-h+1)
                    for j,z,f in product(range(c1+1),range(2),range(c3+1))]
            shape = np.array(allv,dtype=np.int32)
            h,j,z,f,g = shape.T
            ranks = 2*a-h-j+z+f+g
            omitted = h if s0<=2*a else h+(1-z)+(c3-f)
            P = (h+j<=a)&(f+g<=b)
            R = shape[P]
            relrank = ranks[P]
            @cache
            def values(h,g):
                return tuple(comb(m+c0,h)*comb(m+c4,g) for m in ms)
            @cache
            def coeff(h,g,isleft):
                scale = num if isleft else den
                co = newton([s*w for s,w in zip(scale,values(h,g))])
                assert min(co)>=0
                return co
            def weights(rows,isleft):
                out = []
                for h,j,z,f,g in rows.tolist():
                    mult = comb(c1,j)*comb(c3,f)
                    out.append([mult*t for t in coeff(h,g,isleft)])
                return list(zip(*out))
            def totals(rows):
                ans = [0]*len(ms)
                for h,j,z,f,g in rows.tolist():
                    mult = comb(c1,j)*comb(c3,f)
                    ans = [t+mult*w for t,w in zip(ans,values(h,g))]
                return ans
            rw = weights(R,False)
            for u,i in layers:
                if monotonic()>deadline:
                    print("STOP partial",r,M,mode,"completed layers",tested,flush=True)
                    return "stop"
                L = shape[(~P)&(ranks==u)&(omitted<=i)]
                tested += 1
                if not len(L):
                    continue
                live += 1
                # Both large-cell signs are fixed for all m>=2r. The minimum
                # intersection MINUS m and the conflict threshold MINUS m:
                h,j,z,f,g = L.T
                H,J,Z,F,G = R.T
                mi = (c0-h[:,None]-H
                      +np.maximum(0,c1-j[:,None]-J)
                      +np.maximum(0,z[:,None]+Z-1)
                      +np.maximum(0,f[:,None]+F-c3))
                bad = mi < np.maximum(0,u+relrank-2*r-1)
                nb = [np.flatnonzero(row).tolist() for row in bad]
                if a==a0 and u==r and i==a0+1:
                    assert totals(L)==A and totals(R[bad.any(axis=0)])==D
                    attained = True
                for d,(lweights,rweights) in enumerate(zip(weights(L,True),rw)):
                    if not feasible(nb,lweights,list(rweights)):
                        print("coefficient test inconclusive; NOT a counterexample",
                              (r,M,mode,a,u,i,d),flush=True)
                        return "retry"
                    transports += 1
            coeff.cache_clear()
            values.cache_clear()
    assert attained
    print("INFINITE CERTIFICATE: r,M,mode,optimizing a",r,M,mode,opts,
          "layers/nonempty/coefficient transports",(tested,live,transports),
          "boundary (added,removed) at M",(A[0],D[0]),
          "product size at M",score(M,a0),flush=True)
    return "done"

deadline = monotonic()+245
for r in (1,3,5,7,9,11,15,19):
    for M,mode in ((8*(r+1),"boundary"),(64*(r+1),"boundary"),
                   (8*(r+1),"1+1/m")):
        result = diagonal(r,M,mode,deadline)
        if result!="retry":
            break
    if result=="stop":
        break
```
