```python
from itertools import product, combinations
from math import gcd
import numpy as np
from sympy import primitive_root

def search(p):
    n, h, g = p-1, (p-1)//3, int(primitive_root(p))
    inv = [0] + [pow(x,-1,p) for x in range(1,p)]
    log = [n]*p
    for j in range(n):
        log[pow(g,j,p)] = j
    cos = [0] + [log[x]%3 for x in range(1,p)]
    reps = [pow(g,i,p) for i in range(3)]
    C = [(1,i,j) for i,j in product(range(p),repeat=2)]
    C += [(0,1,j) for j in range(p)] + [(0,0,1)]
    idx = {c:i for i,c in enumerate(C)}
    M = len(C)
    def norm(c):
        v = inv[next(x for x in c if x)]
        return tuple(v*x%p for x in c)
    cyclic = [i for i,c in enumerate(C) if i == min(
        idx[norm(c[j:]+c[:j])] for j in range(3))]
    mono = [c[0]==1 and pow(c[1],3,p)==1 and c[2]==c[1]**2%p for c in C]
    def bits(flags):
        return int.from_bytes(np.packbits(flags,bitorder='little').tobytes(),'little')
    nonmono = bits(np.logical_not(mono))
    def label(u,v):
        return v*inv[u]%p if u else p if v else p+1
    labels = np.array([[label(c[i],c[(i+1)%3]) for c in C] for i in range(3)])
    edge_bits = [[bits(row==j) for j in range(p+2)] for row in labels]
    labels = labels.T.tolist()
    vertices = np.asarray(C)
    local_c = np.asarray([(1,t,0) for t in range(p)]+[(0,1,0),(0,0,0)])
    def pairs(inds, edges):
        out = []
        for i in inds:
            s = reps[i]
            out.append((s,0))
            # The ratios r and 1/r give the same orbit after swapping endpoints.
            out.extend((s,s*pow(g,3*t,p)%p) for t in range(1,h//2+1))
        for i in edges:
            out.extend((reps[i],pow(g,(i+1)%3+3*t,p)) for t in range(h))
        return out
    def seed_table(a, pairs, coeff):
        mat = np.zeros((3,len(pairs)),dtype=np.int64)
        for j,(s,y) in enumerate(pairs):
            k = inv[(y-s)%p]
            mat[cos[s],j] -= pow(s,a,p)*k
            if y:
                mat[cos[y],j] += pow(y,a,p)*k
        return ((coeff @ mat)%p).astype(np.int16)
    fullpairs = pairs(range(3),range(3))
    localpairs = pairs((0,1),(0,))
    S,T,F = {},{},{}
    for a in range(1,h+1):
        S[a] = seed_table(a,fullpairs,vertices)
        T[a] = seed_table(a,localpairs,local_c)
        xpow = np.array([pow(x,a-1,p) for x in range(1,p)])
        F[a] = ((vertices[:,cos[1:]]*xpow)%p).astype(np.int16)
    def orbit_rule(a,b):
        A,B = 3*(a-1),3*(b-1)
        dx,dy = gcd(n,A),gcd(n,B)
        t = n//dx
        v = pow(A//dx,-1,t) if t>1 else 0
        d = gcd(n,t*B)
        x,y = np.array(log)[:,None],np.array(log)[None,:]
        K = np.where(x==n, n*p + np.where(y==n,n,y%dy),
                     (x%dx)*p + np.where(y==n,n,(y-(x//dx)*v*B)%d))
        K = K.astype(np.int16)
        u,w = np.divmod(np.arange(p*p),p)
        weights = n//np.gcd(np.gcd(n,(u!=n)*A),(w!=n)*B)
        def count(X,Y):
            keys = np.sort(K[X,Y],axis=-1)
            return (weights[keys[...,0]] +
                    ((keys[...,1:]!=keys[...,:-1])*weights[keys[...,1:]]).sum(axis=-1))
        return count
    def direct(a,b,i,j):
        f = [0]+[x*int(F[a][i,x-1])%p for x in range(1,p)]
        z = [0]+[x*int(F[b][j,x-1])%p for x in range(1,p)]
        return sorted({((f[y]-f[x])*inv[y-x]%p,(z[y]-z[x])*inv[y-x]%p)
                       for x,y in combinations(range(p),2)})
    best, record = p*p,None
    tested = covered = 0
    def evaluate(a,b,I,J,count):
        nonlocal best,record,tested
        if not len(I):
            return
        I,J = np.asarray(I),np.asarray(J)
        f,z = F[a][I].astype('int64'),F[b][J].astype('int64')
        f -= f[:,:1].copy()
        z -= z[:,:1].copy()
        i = np.argmax((f!=0)|(z!=0),axis=1)
        rows = np.arange(len(I))
        det = ((i[:,None]+1)*np.arange(1,p)*
               (f[rows,i,None]*z-z[rows,i,None]*f))%p
        j = np.argmax(det!=0,axis=1)
        assert np.all(det[rows,j]!=0)
        vals = count(S[a][I],S[b][J])
        tested += len(vals)
        q = int(np.argmin(vals))
        val = int(vals[q])
        if val < best:
            ui,vi = int(I[q]),int(J[q])
            w = (0,1,int(i[q])+1,int(j[q])+1,int(det[q,j[q]]))
            dirs = direct(a,b,ui,vi)
            assert len(dirs)==val
            best,record = val,(a,b,C[ui],C[vi],w)
            if val <= p:
                print("COUNTEREXAMPLE",p,g,best,record,"slopes",dirs,flush=True)
                raise SystemExit
    initial = (1,1+h//2)
    evaluate(*initial,[idx[(1,0,0)]],[idx[(1,0,0)]],orbit_rule(*initial))
    for a in range(1,h+1):
        for b in range(max(a,2),h+1):
            count = orbit_rule(a,b)
            if a==b:
                # The two coefficient rows have rank two; GL(2,p) gives RREF.
                ps = [(idx[(1,0,t)],idx[(0,1,s)]) for t,s in product(range(p),repeat=2)]
                ps += [(idx[(1,t,0)],idx[(0,0,1)]) for t in range(p)]
                ps.append((idx[(0,1,0)],idx[(0,0,1)]))
                covered += len(ps)
                for k in range(0,len(ps),256):
                    I,J = zip(*ps[k:k+256])
                    evaluate(a,b,I,J,count)
                continue
            # A two-coset direction set is a subset of the full one. Its count
            # depends only on the two projective coefficient pairs for that edge.
            can = count(T[a][:,None,:],T[b][None,:,:]) < best
            masks = [[0]*(p+2) for _ in range(3)]
            for u in range(p+2):
                allowed = np.flatnonzero(can[u])
                for e in range(3):
                    value = 0
                    for v in allowed:
                        value |= edge_bits[e][v]
                    masks[e][u] = value
            # For a=1 shear the first height by a multiple of x, then scale it.
            # Otherwise rotate cosets by multiplying the domain by g.
            Is = range(p*p,M) if a==1 else cyclic
            Ib,Jb = [],[]
            for i in Is:
                l0,l1,l2 = labels[i]
                mask = masks[0][l0] & masks[1][l1] & masks[2][l2]
                if mono[i]:
                    mask &= nonmono
                covered += M-(sum(mono) if mono[i] else 0)
                while mask:
                    lo = mask & -mask
                    Ib.append(i)
                    Jb.append(lo.bit_length()-1)
                    mask ^= lo
                    if len(Ib)==256:
                        evaluate(a,b,Ib,Jb,count)
                        Ib,Jb = [],[]
            evaluate(a,b,Ib,Jb,count)
    print("p,g,representatives,full counts (incl. incumbent),exact min,params,witness:",
          p,g,covered,tested,best,record,flush=True)
    if p in (13,19):
        assert best=={13:21,19:30}[p]

for p in (7,13,19,31,37,43,61,67,73):
    search(p)
```
