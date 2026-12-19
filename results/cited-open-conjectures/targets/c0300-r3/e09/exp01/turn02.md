```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Generate cubic polyhedra by subdividing two edges of one face and joining
# the subdivision vertices. Keep the insertion if it creates a smallest face.
tet = ((0,1,2),(0,3,1),(0,2,3),(1,3,2))
def darts(faces):
    n = 2*len(faces)-4
    rot = [{} for _ in range(n)]
    left = {}
    for f in faces:
        for i,u in enumerate(f):
            v = f[(i+1)%len(f)]
            rot[u][f[i-1]] = v
            left[u,v] = len(f)
    return rot,left

def key(rot,left,root=None):
    # Canonical unoriented map code; if root is specified it has label 0.
    flags = defaultdict(list)
    for u in range(len(rot)) if root is None else (root,):
        for v in rot[u]:
            a,b = left[u,v],left[v,u]
            c = left[u,rot[u][v]]
            # The third incident face length is independent of orientation.
            c = sum(left[u,z] for z in rot[u])-a-b
            d = sum(left[v,z] for z in rot[v])-a-b
            flags[a,b,c,d].append((u,v,1))
            flags[b,a,c,d].append((u,v,-1))
    candidates = flags[min(flags,key=lambda k:(len(flags[k]),k))]
    best = None
    for u,v,sgn in candidates:
        ids = [-1]*len(rot)
        ids[u],ids[v] = 0,1
        queue,parents = [u,v],[v,u]
        code = bytearray()
        for i,z in enumerate(queue):
            p = parents[i]
            q = rot[z][p]
            r = rot[z][q]
            for w in (p,q,r) if sgn==1 else (p,r,q):
                if ids[w]<0:
                    ids[w] = len(queue)
                    queue.append(w)
                    parents.append(z)
                code.append(ids[w])
        b = bytes(code)
        if best is None or b<best:
            best = b
    return best

def children(faces):
    n = 2*len(faces)-4
    where = {(u,f[(i+1)%len(f)]):h for h,f in enumerate(faces)
             for i,u in enumerate(f)}
    for h,f in enumerate(faces):
        L = len(f)
        for i,j in combinations(range(L),2):
            s = min(j-i,L-j+i)+2
            if s>5:
                continue
            u,v = f[i],f[(i+1)%L]
            w,z = f[j],f[(j+1)%L]
            h1,h2 = where[v,u],where[z,w]
            if any(k!=h and len(g)+(k==h1)+(k==h2)<s
                   for k,g in enumerate(faces)):
                continue
            out = list(faces)
            for k,after,new in ((h1,v,n),(h2,z,n+1)):
                g = out[k]
                t = g.index(after)+1
                out[k] = g[:t]+(new,)+g[t:]
            out[h] = (n,)+f[i+1:j+1]+(n+1,)
            out.append((n+1,)+f[j+1:]+f[:i+1]+(n,))
            yield tuple(out)

def rational_vector(x):
    a = [F(float(t)).limit_denominator(10**6) for t in x]
    d = lcm(*(v.denominator for v in a))
    return d,[int(v*d) for v in a]

def parity_lp(rot,root):
    labels = sorted(set(range(len(rot)))-{root})
    idx = {v:i for i,v in enumerate(labels)}
    n = len(labels)
    adj = [sum(1<<idx[u] for u in rot[v] if u!=root) for v in labels]
    T = tuple(sorted(idx[u] for u in rot[root]))
    pm = sum(1<<v for v in T)
    full = (1<<n)-1
    def visit(avail,mask,blocked):
        if not avail:
            if (mask|blocked|pm)==full:
                yield mask
            return
        b = avail&-avail
        rest = avail^b
        yield from visit(rest,mask,blocked)
        N = adj[b.bit_length()-1]
        yield from visit(rest&~N,mask|b,blocked|N)
    # Interior-maximal sets of each exact port trace suffice: excess interior
    # marginals may be thinned without changing that trace.
    I = list(visit(full,0,0))
    alpha = max(s.bit_count() for s in I)
    tight = 8*alpha==3*n
    if tight:
        I = [s for s in I if s.bit_count()==alpha]
    P = np.array([[(s>>v)&1 for s in I] for v in range(n)],dtype=np.int8)
    odd = np.array([(s&pm).bit_count()%2 for s in I],dtype=np.int8)
    interior = [v for v in range(n) if v not in T]
    E = np.vstack((np.ones(len(I),dtype=np.int8),P[list(T)]))
    U = -P[interior]
    res = linprog(-odd,A_eq=E,b_eq=[1,3/8,3/8,3/8],
                  A_ub=U,b_ub=[-3/8]*len(interior),method="highs-ds")
    edges = [(i,j) for i in range(n) for j in range(i) if adj[i]>>j&1]
    if not res.success:
        print("LP FLAG",res.message,n,T,edges,flush=True)
        raise ArithmeticError("needs exact separation")
    sel = np.flatnonzero(res.x>0)
    d,x = rational_vector(res.x[sel])
    counts = P[:,sel].astype(object) @ np.array(x,dtype=object)
    assert min(x)>=0 and sum(x)==d
    assert all(8*counts[v]==3*d for v in T)
    assert all(8*z>=3*d for z in counts)
    value = F(sum(t*int(odd[j]) for j,t in zip(sel,x)),d)
    e,y = rational_vector(np.r_[-res.eqlin.marginals,-res.ineqlin.marginals])
    assert min(y[4:],default=0)>=0
    lhs = np.array(y[:4],dtype=object)@E+np.array(y[4:],dtype=object)@U
    assert all(a>=e*int(o) for a,o in zip(lhs,odd))
    assert F(8*y[0]+3*(sum(y[1:4])-sum(y[4:])),8*e)==value
    cert = (T,edges,alpha,d,[(I[j],t) for j,t in zip(sel,x)],e,y)
    return value,tight,cert

def run():
    start = monotonic()
    level = [tet]
    for m in range(4,21,2):
        hist = Counter()
        tight_count = 0
        best = None
        for h,faces in enumerate(level):
            tri = [set(f) for f in faces if len(f)==3]
            eligible = set.intersection(*tri) if tri else set(range(m))
            if eligible:
                rot,left = darts(faces)
                seen = set()
                for r in sorted(eligible):
                    k = key(rot,left,r)
                    if k in seen:
                        continue
                    seen.add(k)
                    value,tight,cert = parity_lp(rot,r)
                    hist[value] += 1
                    tight_count += tight
                    if best is None or value<best:
                        best,witness = value,cert
                    if value<F(1,8):
                        print("STRICT HIT",value,cert,flush=True)
                        return
            if monotonic()-start>270:
                print("partial level",m,h+1,"of",len(level),
                      {str(k):v for k,v in sorted(hist.items())},flush=True)
                if best is not None:
                    print("best",best,witness,flush=True)
                return
        print("completion order",m,"polyhedra",len(level),"root orbits",sum(hist.values()),
              "tight",tight_count,"exact max-odd histogram",
              {str(k):v for k,v in sorted(hist.items())},flush=True)
        if best is not None:
            print("minimum",best,"certificate (ports,edges,alpha,primal denominator,"
                  "mask/numerator pairs,dual denominator,dual coefficients)",witness,flush=True)
        if m==20:
            break
        nxt = {}
        for faces in level:
            for g in children(faces):
                k = key(*darts(g))
                if k not in nxt:
                    nxt[k] = g
            if monotonic()-start>270:
                print("time limit while generating next order",flush=True)
                return
        level = list(nxt.values())

run()
```
