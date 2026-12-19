```python
from itertools import product, permutations, combinations
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, lcm, ceil, floor
import numpy as np

def canon(y):
    return max(tuple(sorted(y, reverse=True)), tuple(sorted((-z for z in y), reverse=True)))

def orbit(y):
    return {tuple(b*z for z in p) for p in permutations(y) for b in (1,-1)}

def grid(n):
    return np.array([y for y in product(range(-n,n+1), repeat=3)
                     if (y[0]-y[1])%2 == (y[1]-y[2])%2 == 0], dtype=np.int64)

R = np.array(list(product((-1,1), repeat=3)), dtype=np.int64)
reps = sorted({canon(y) for y in grid(3) if max(map(abs,y)) > 1})
seed = reps.index(canon((2,-2,0)))
O = [orbit(p) for p in reps]
base = set(map(tuple,R))
print("orbit indices", list(enumerate(reps)), "seed", seed, flush=True)

def facets3(V):
    i,j,k = np.array(list(combinations(range(len(V)),3))).T
    n = np.cross(V[j]-V[i], V[k]-V[i])
    b = (n*V[i]).sum(axis=1)
    z = n@V.T - b[:,None]
    nz = np.any(n!=0,axis=1)
    n = np.vstack((n[nz & (z.max(axis=1)<=0)], -n[nz & (z.min(axis=1)>=0)]))
    n = np.unique(n//np.gcd.reduce(abs(n),axis=1)[:,None],axis=0)
    return tuple(map(tuple,np.column_stack((n,(n@V.T).max(axis=1)))))

def mixed_normals(V,fac):
    i,j = np.array(list(combinations(range(len(V)),2))).T
    diff = V[j]-V[i]
    I = np.eye(3,dtype=np.int64)
    ns = np.vstack([np.array(fac)[:,:3],I,-I] +
                   [s*np.cross(diff,a) for s in (1,-1) for a in I])
    ns = ns[np.any(ns!=0,axis=1)]
    ns = np.unique(ns//np.gcd.reduce(abs(ns),axis=1)[:,None],axis=0)
    h = (ns@V.T).max(axis=1)
    r = abs(ns).sum(axis=1)
    assert np.all(h>=r)
    return ns,h,h-r

gridm = [grid(3*m) for m in range(4)]
perms = [(0,1,2),(1,0,2),(1,2,0)]
K = list(product((1,-1), range(3)))
fixed = [np.array([np.all(Y==b*Y[:,perms[k]],axis=1) for b,k in K])
         for Y in gridm]
G = list(product((1,-1),K))
irr = list(product(range(2), range(2), range(3)))
s3 = ((1,1,1),(1,-1,1),(2,0,-1))
size = (1,3,2)
W = np.array([[size[k]*e**i*b**j*s3[c][k] for e,(b,k) in G]
              for i,j,c in irr],dtype=np.int64)
ilam = irr.index((1,0,1))
tau = np.array([size[k]*s3[1][k] for b,k in K],dtype=np.int64)
D = []
for e,(b,k) in G:
    d = np.convolve([1,-1],[1,-e])
    for ell in ((1,1,1),(1,2),(3,))[k]:
        d = np.convolve(d,[1]+[0]*(ell-1)+[-b**ell])
    D.append(d)
D = np.array(D).T

def fibers(V,fac):
    ns,h,gap = mixed_normals(V,fac)
    out = []
    for m,Y in enumerate(gridm):
        slack = m*h[:,None] - ns@Y.T
        ok = slack.min(axis=0)>=0
        n = np.full(ok.sum(),m,dtype=np.int64)
        d = np.ones_like(n)
        for t,z in zip(gap[gap>0],slack[gap>0][:,ok]):
            take = z*d < n*t
            n[take],d[take] = z[take],t
        g = np.gcd(n,d)
        rats,ix = np.unique(np.column_stack((n//g,d//g)),axis=0,return_inverse=True)
        counts = np.zeros((len(rats),6),dtype=np.int64)
        np.add.at(counts,ix,fixed[m][:,ok].T)
        out.append({(int(p),int(q)):c for (p,q),c in zip(rats,counts)})
    return out

def analyze(F):
    # B + C*H + sum A[p,q]*floor(p*H/q) equals 24 times the multiplicity.
    B = np.zeros((2,12),dtype=np.int64)
    C = np.zeros_like(B)
    A = defaultdict(lambda:np.zeros_like(B))
    Ns = []
    for m,f in enumerate(F):
        z = sum(f.values())
        Ns.append(np.r_[sum((2*(p//q)+1)*cnt for (p,q),cnt in f.items()),z])
        for i in (2,3):
            if m>i: continue
            U = W*D[i-m]
            B[i-2] += U@np.tile(z,2)
            for (p,q),cnt in f.items():
                a = 2*(U[:,:6]@cnt)
                C[i-2] += (p//q)*a
                if p%q: A[p%q,q][i-2] += a
    M1 = B+C
    assert np.all(M1%24==0)
    M1 = M1//24
    traces = np.array([sum(D[i-m]*Ns[m] for m in range(i+1)) for i in (2,3)])
    assert np.array_equal(traces@W.T,24*M1)
    correction_terms = []
    for m,t in ((2,1),(2,2),(1,0),(1,1)):
        z = sum(cnt for (p,q),cnt in F[m].items() if p>=q*t)
        assert tau@z%12==0
        correction_terms.append(int(tau@z//12))
    sr,rr,s,r = correction_terms
    assert M1[0,ilam] == -1+sr-rr-s+r

    neg = {}
    maxperiod = 1
    for i,j in product(range(2),range(12)):
        b,c = int(B[i,j]),int(C[i,j])
        a = [(p,q,int(v[i,j])) for (p,q),v in A.items() if v[i,j]]
        slope = c+sum((Fraction(p*w,q) for p,q,w in a),Fraction(0))
        period = lcm(*(q for p,q,w in a))
        maxperiod = max(maxperiod,period)
        def val(H):
            z = b+c*H+sum(w*(p*H//q) for p,q,w in a)
            assert z%24==0
            return z//24
        # Exact bounds on the residual after replacing floors by their arguments.
        lo = b-sum(Fraction(w*(q-1),q) for p,q,w in a if w>0)
        hi = b-sum(Fraction(w*(q-1),q) for p,q,w in a if w<0)
        tail = None
        if slope>0:
            stop = max(0,ceil(-lo/slope)-1)
        elif slope<0:
            stop = max(0,floor(hi/(-slope)))
            tail = ('from',stop+1)
        elif lo>=0:
            stop = 0
        else:
            stop = period
            tail = ('period',period)
        bad = tuple((H,z) for H in range(1,stop+1) if (z:=val(H))<0)
        if bad or (tail and tail[0]=='from'):
            neg[(i+2,irr[j])] = (bad,tail)
    return M1,neg,maxperiod,correction_terms,Ns,traces

main = {ids for k in (0,1,2) for ids in combinations(range(len(O)),k)}
extra = {tuple(sorted((*ids,seed))) for ids in combinations([i for i in range(len(O)) if i!=seed],2)}
hulls = {}
for ids in sorted(main|extra,key=lambda a:(len(a),a)):
    V = np.array(sorted(base.union(*(O[i] for i in ids))),dtype=np.int64)
    fac = facets3(V)
    if fac not in hulls: hulls[fac] = [ids,V,False,False]
    if ids in main: hulls[fac][2]=True
    if seed in ids: hulls[fac][3]=True
print("distinct hulls incl R; primary, seed-plus-up-to-two, union:",
      sum(x[2] for x in hulls.values()),sum(x[3] for x in hulls.values()),len(hulls),flush=True)

stats = [Counter() for _ in range(3)]
lams = [Counter() for _ in range(3)]
negcases = {}
for fac,(ids,V,primary,seeded) in hulls.items():
    F = fibers(V,fac)
    M1,neg,period,terms,Ns,tr = analyze(F)
    for idx,yes in enumerate((primary,seeded,True)):
        if not yes: continue
        st = stats[idx]
        st['hulls'] += 1
        st['negative at H=1'] += int(M1.min()<0)
        st['negative at any H'] += int(bool(neg))
        st['negative degree 2'] += int(any(k[0]==2 for k in neg))
        st['negative degree 3'] += int(any(k[0]==3 for k in neg))
        st['max scalar floor period'] = max(st['max scalar floor period'],period)
        lams[idx][int(M1[0,ilam])] += 1
    if ids in ((),(seed,)):
        print("special",ids,"tau(S+R,2R,S,R)",terms,"H=1 N1,N2,N3",
              [z.tolist() for z in Ns[1:]],"phi2,phi3 traces",tr.tolist(),
              "phi2,phi3 multiplicities",M1.tolist(),"floor period",period,flush=True)
    if neg:
        negcases[ids]=neg
        print("negative hull",ids,"character (axial bit,global bit,S3 trivial/sign/std):",
              [(k, bad[:8],("last",bad[-1]) if len(bad)>8 else "",tail)
               for k,(bad,tail) in neg.items()],flush=True)
for label,st,hist in zip(("primary","seeded","union"),stats,lams):
    print(label,dict(st),"lambda at H=1 histogram",sorted(hist.items()))
```
