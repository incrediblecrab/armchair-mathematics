```python
from collections import Counter
from math import gcd
import numpy as np
import sympy as sp

# Complete the torus-normalizer actions of PSL(2,q) in the degree window:
# include nonsplit pairs and nonprime q. Points are binary quadratic forms
# up to scalar, so both types of pairs can be handled over F_q itself.
def field(q, p, e):
    if e == 1:
        v = np.arange(q, dtype=np.int32)
        return (v[:, None] + v) % p, (v[:, None] * v) % p, None
    digits = [[(i // p**j) % p for j in range(e)] for i in range(q)]
    x = sp.Symbol("x")
    f = next(z for z in digits if z[0] and
             sp.Poly.from_list([1, *reversed(z)], x, modulus=p).is_irreducible)
    def enc(z):
        return sum((a % p) * p**j for j, a in enumerate(z))
    add = np.empty((q, q), dtype=np.int32)
    mul = np.empty_like(add)
    for i, a in enumerate(digits):
        for j, b in enumerate(digits):
            add[i,j] = enc([u+v for u,v in zip(a,b)])
            t = [0]*(2*e-1)
            for s,u in enumerate(a):
                for h,v in enumerate(b):
                    t[s+h] += u*v
            for h in range(2*e-2, e-1, -1):
                for s,c in enumerate(f):
                    t[h-e+s] -= t[h]*c
            mul[i,j] = enc(t[:e])
    return add, mul, tuple([*f, 1])

def matrix_group(q, add, mul, neg):
    # Unique PGL representatives: a=1, or (a,b)=(0,1).
    b,c,d = np.indices((q,q,q), dtype=np.int16).reshape(3,-1)
    c0,d0 = np.indices((q,q), dtype=np.int16).reshape(2,-1)
    mats = np.concatenate((np.stack((np.ones_like(b),b,c,d),axis=1),
                           np.stack((np.zeros_like(c0),np.ones_like(c0),c0,d0),axis=1)))
    a,b,c,d = mats.T
    det = add[mul[a,d], neg[mul[b,c]]]
    squares = np.zeros(q, dtype=bool)
    squares[mul.diagonal()[1:]] = True
    G = mats[squares[det]]
    assert len(G) == q*(q*q-1)//gcd(q-1,2)
    return G

def analyse(q, p, e, types):
    add,mul,modulus = field(q,p,e)
    neg = (add == 0).argmax(axis=1)
    inv = (mul == 1).argmax(axis=1)
    G = matrix_group(q,add,mul,neg)
    minus_two = neg[add[1,1]]
    def coeff(i):
        i = np.asarray(i)
        return (np.asarray(i < q*q, dtype=np.int32),
                np.where(i < q*q, i//q, np.where(i < q*q+q,1,0)),
                np.where(i < q*q+q, i%q, 1))
    def act(g,form):
        a,b,c,d = np.moveaxis(g,-1,0)
        A,B,C = form
        def lin(x,u,y,v,z,w):
            return add[add[mul[x,u],mul[y,v]],mul[z,w]]
        U = lin(A,mul[d,d], B,neg[mul[c,d]], C,mul[c,c])
        V = lin(A,mul[minus_two,mul[b,d]], B,add[mul[a,d],mul[b,c]],
                C,mul[minus_two,mul[a,c]])
        W = lin(A,mul[b,b], B,neg[mul[a,b]], C,mul[a,a])
        assert np.all((U != 0) | (V != 0) | (W != 0))
        return np.where(U != 0, q*mul[V,inv[U]] + mul[W,inv[U]],
                        np.where(V != 0, q*q + mul[W,inv[V]], q*q+q))
    for typ in types:
        if typ == "split":
            base = q*q  # XY, roots 0 and infinity
        else:
            t = np.arange(q)
            base = next(b*q+c for b in range(q) for c in range(q)
                        if np.all(add[add[mul[t,t],mul[b,t]],c] != 0))
        targets = act(G,coeff(base))
        V, first = np.unique(targets,return_index=True)
        n = len(V)
        assert n == q*(q+(1 if typ == "split" else -1))//2
        reps = np.zeros(q*q+q+1, dtype=np.int32)
        reps[V] = first
        H = G[targets == base]
        assert len(H)*n == len(G)
        color = np.full(q*q+q+1, -1, dtype=np.int32)
        seeds,sizes = [],[]
        for v in [base,*V]:
            if color[v] >= 0:
                continue
            orb = np.unique(act(H,coeff(v)))
            assert np.all(color[orb] == -1)
            color[orb] = len(seeds)
            seeds.append(int(v))
            sizes.append(len(orb))
        r = len(seeds)
        assert sum(sizes) == n and sizes[0] == 1
        Q = np.empty((r,r,r),dtype=np.int32)
        forms = coeff(V)
        for h,v in enumerate(seeds):
            dest = act(G[reps[v]],forms)
            assert np.array_equal(np.sort(dest), V)
            Q[:,h,:] = np.bincount(r*color[V]+color[dest],
                                     minlength=r*r).reshape(r,r)
        assert np.all((Q[:,:,0] > 0).sum(axis=1) == 1)
        rev = Q[:,:,0].argmax(axis=1)
        assert np.array_equal(rev[rev],np.arange(r))
        sizes = np.array(sizes)
        def layers(M):
            front = np.array([0])
            seen = np.zeros(r,dtype=bool)
            L = []
            while len(front):
                seen[front] = True
                L.append(front)
                front = np.flatnonzero(M[front].any(axis=0) & ~seen)
            assert seen.all(), ("disconnected",q,typ)
            return L
        def array(M,L):
            B,C = [],[]
            for i,layer in enumerate(L):
                for j,result in ((i-1,C),(i+1,B)):
                    if 0 <= j < len(L):
                        v = M[np.ix_(layer,L[j])].sum(axis=1)
                        if np.any(v != v[0]):
                            return None
                        result.append(int(v[0]))
            return tuple(B),tuple(C)
        hist, mult = Counter(),Counter()
        live,dr = [],[]
        for j in range(1,r):
            t = int(rev[j])
            if t < j:
                continue
            M = Q[j] if j == t else Q[j]+Q[t]
            assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
            assert np.all(M.sum(axis=1) == M[0].sum())
            L = layers(M)
            d = len(L)-1
            hist[d] += 1
            if d >= 5:
                name = tuple(seeds[z] for z in sorted({j,t}))
                live.append((M,name))
                arr = array(M,L)
                if arr:
                    dr.append(((name,),arr))
        def extend(start,M,names):
            for z in range(start,len(live)):
                extra,name = live[z]
                both = M+extra
                L = layers(both)
                d = len(L)-1
                mult[d] += 1
                if d >= 5:
                    arr = array(both,L)
                    if arr:
                        dr.append((names+(name,),arr))
                    extend(z+1,both,names+(name,))
        for z,(M,name) in enumerate(live):
            extend(z+1,M,(name,))
        print("q,type,n,rank,single diam,multi visited,DR:",
              q,typ,n,r,dict(sorted(hist.items())),dict(sorted(mult.items())),dr,
              flush=True)
        if dr:
            print("rebuild: characteristic, modulus low-first, base form ID:",
                  p,modulus,base,flush=True)
        yield hist,mult,dr

total_h,total_m = Counter(),Counter()
actions = unions = num_dr = 0
for q in range(2,93):
    fac = sp.factorint(q)
    if len(fac) != 1:
        continue
    (p,e), = fac.items()
    types = [t for t,s in (("split",1),("nonsplit",-1))
             if 257 <= q*(q+s)//2 <= 4095 and not (t == "split" and e == 1)]
    if not types:
        continue
    for hist,mult,dr in analyse(q,int(p),e,types):
        total_h.update(hist)
        total_m.update(mult)
        unions += (1 << sum(hist.values()))-1
        actions += 1
        num_dr += len(dr)
print("new actions, nonempty unions covered, single diameters, visited multi diameters, DR d>=5:",
      actions,unions,dict(sorted(total_h.items())),dict(sorted(total_m.items())),num_dr)
```
