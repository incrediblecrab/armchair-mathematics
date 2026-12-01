```python
from math import comb, floor
from fractions import Fraction
from collections import Counter
import numpy as np

# Close the small-field gaps left by the tail bounds. Split off the first
# r-1 coordinates B, a variable middle block, and the final retained layer.
# Project the largest proper flat of a flag to the middle block. Conditional
# on its image S, all its flags lie in the inverse image of S. In that space
# retain the bits D at the pivots of S (and the original bits B and top).
# We need one weight for each B and each binary word D of length b <= r-1.
def tables(r,q):
    R = r-1
    shift = (comb(r,2)+R*R)*q.bit_length()+8*r+32
    Z = 1<<shift
    P = [1,1]
    for k in range(2,r+1):
        P.append(P[-1]-Z*P[-2])
    pw = [q**i for i in range(2*r)]
    Q = [[1]]
    for j in range(1,2*r):
        Q.append([1]+[Q[-1][i-1]+pw[i]*Q[-1][i] for i in range(1,j)]+[1])
    mats = [None]
    for j in range(1,2*r):
        mats.append([[((-1)**(k-d+1)*P[k-d]*pw[j-k]*Q[j-1-d][k-1-d],
                       (-1)**(k-d+1)*P[k-d]*Q[j-d][k-d]) for d in range(k)]
                     for k in range(min(R,j)+1)])
    a = [[1]+[0]*R]
    for j in range(1,r):
        for B in range(1<<(j-1)):
            x = a[B]
            y = [0]*r
            for k in range(1,j+1):
                y[k] = sum(u*x[d]+v*y[d] for d,(u,v) in enumerate(mats[j][k]))
            a.append([s+t for s,t in zip(x,y)])
    def pull(x,j):
        out,z = list(x),list(x)
        for k in range(R,0,-1):
            t = z[k]
            for d,(u,v) in enumerate(mats[j][k]):
                out[d] += u*t
                z[d] += v*t
        return out
    fin = [(-1)**(r-d+1)*P[r-d-1] for d in range(r)]
    rows = []
    for b in range(r):
        f = [pull(fin,r+b)]
        for j in range(b-1,-1,-1):
            f = [x for t in f for x in (t,pull(t,r+j))]
        rows.append(f)

    # Invert "projection contained in S" to "projection equals S".
    # If omitted pivot positions I are zero-based, the echelon count
    # times mu(U,S) is prod_{i in I}(-q^(b-1-i)): every omitted-before-
    # retained pair comes from echelon multiplicity, omitted-before-omitted
    # pairs come from the subspace-lattice Mobius number. Process positions
    # from right to left; b decreases in-place to avoid double application.
    for k in range(1,r):
        for b in range(R,k-1,-1):
            j = b-k
            low = (1<<j)-1
            prev = rows[b-1]
            for D,x in enumerate(rows[b]):
                y = prev[(D&low)|((D>>(j+1))<<j)]
                rows[b][D] = [s-pw[k-1]*t for s,t in zip(x,y)]
    return a,[x for level in rows for x in level],shift

def unpack(x,k,degree):
    Z = 1<<k
    a = []
    for i in range(degree+1):
        t = ((x+Z//2)&(Z-1))-Z//2
        a.append(t)
        x = (x-t)>>k
    assert x==0
    return a

def dot(a,b):
    return sum(s*t for s,t in zip(a,b))

def get_sep(a,b):
    lo,hi = a+(b-a)*0.4,b-(b-a)*0.4
    d = 1
    while floor(lo*d)+1 >= hi*d:
        d *= 2
    return Fraction(floor(lo*d)+1,d)

def propose(a,v,r,q,k):
    R,m = r-1,(r-1)//2
    def select(b):
        mask = (1<<b)-1
        alt = sum(1<<j for j in range(0,b,2))
        return sorted(set([0,mask,alt,mask^alt,mask//2,mask^1 if b else 0,
                           1 if b else 0,1<<(b-1) if b else 0]))
    roots = []
    for B in select(R):
        for b in range(r):
            for D in select(b):
                g = unpack(dot(a[B],v[(1<<b)-1+D]),k,m)
                if min(g)<=0:
                    return None,("sample coefficient",B,b,D,g)
                z = np.roots([c*(-q)**i/g[0] for i,c in reversed(list(enumerate(g)))])
                if max(abs(z.imag))>1.e-7:
                    return None,("sample roots",B,b,D,g)
                roots.append(sorted(z.real))
    roots = np.array(roots)
    lo,hi = roots.max(axis=0)[:-1], roots.min(axis=0)[1:]
    if not all(lo<hi):
        return None,("sample overlap",list(zip(lo,hi)))
    return [get_sep(x,y) for x,y in zip(lo,hi)],None

def specialize(tables,probe):
    if probe=="lead":
        return [[g[-1] for g in row] for row in tables]
    x,y = probe.numerator,probe.denominator
    m = max(len(g)-1 for g in tables[0])
    mon = [[x**i*y**(d-i) for i in range(d+1)] for d in range(m+1)]
    return [[dot(g,mon[len(g)-1]) for g in row] for row in tables]

def verify(ap,vp,s):
    # Bound a linear form over all B in an interval by its minimum over
    # the coordinate bounding box. Subdivide only if that bound is loose;
    # every leaf is the exact weight, so this is not a heuristic sign test.
    size = len(ap)
    nodes = [None]*size+[(a,a) for a in ap]
    for i in reversed(range(1,size)):
        x,X = nodes[2*i]
        y,Y = nodes[2*i+1]
        nodes[i] = ([min(a,b) for a,b in zip(x,y)],[max(a,b) for a,b in zip(X,Y)])
    checked = 0
    for j,row in enumerate(vp):
        va = [s*t for t in row]
        positive = [(i,t) for i,t in enumerate(va) if t>0]
        negative = [(i,t) for i,t in enumerate(va) if t<0]
        stack = [1]
        while stack:
            i = stack.pop()
            x,X = nodes[i]
            checked += 1
            lower = sum(t*x[d] for d,t in positive)+sum(t*X[d] for d,t in negative)
            if lower<=0:
                if i>=size:
                    return checked,(i-size,j,lower)
                stack.extend((2*i,2*i+1))
    return checked,None

totals = Counter()
for r,qs in [(8,(2,)),(9,(2,3)),(10,(2,3)),(11,(2,3)),(12,(2,3,4))]:
    R,m = r-1,(r-1)//2
    for q in qs:
        a,v,k = tables(r,q)
        seps,err = propose(a,v,r,q,k)
        if err:
            print("unresolved",r,q,err,flush=True)
            continue
        aa = [[unpack(t,k,d//2) for d,t in enumerate(x)] for x in a]
        vv = [[unpack(t,k,m-d//2) for d,t in enumerate(x)] for x in v]
        probes = [(Fraction(0),1)]+[(-q*t,(-1)**j) for j,t in enumerate(seps,1)]+[("lead",1)]
        nodes = 0
        for p,s in probes:
            count,err = verify(specialize(aa,p),specialize(vv,p),s)
            nodes += count
            if err:
                B,idx,margin = err
                b = (idx+1).bit_length()-1
                print("separator miss (r,q,B,b,D,probe,value,gamma)",r,q,B,b,
                      idx+1-(1<<b),str(p),margin,unpack(dot(a[B],v[idx]),k,m),flush=True)
                break
        if not err:
            totals["rank-field pairs"] += 1
            totals["projection weights"] += len(a)*len(v)
            totals["exact weight signs"] += len(probes)*len(a)*len(v)
            print("certified r,q",r,q,"all",len(a)*len(v),"projection weights;",
                  "common t at -q*t",list(map(str,seps)),"box tests",nodes,flush=True)
print("totals",dict(totals))
```
