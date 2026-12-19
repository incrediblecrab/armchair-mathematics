```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
import numpy as np

def torus(e, q):
    d = gcd(3, q-e)
    return (q*q+e*q+1)//d, (q*q-1)//d, (q-e)//d

for e, start in [(1, 2), (-1, 3)]:
    # Among the exceptional subgroup orders, only 168 and 2520
    # have a prime factor >=7, and their 7-part is exactly 7.
    print("exceptional order screen", e,
          [q for q in range(start, 89) if 2520 % torus(e,q)[0] == 0])
    for q in [x for x in (2,3,4,5,7,8,9) if x >= start]:
        T,M,A = torus(e,q)
        B = gcd(M,3*T)
        regular_absent = M-A-B+gcd(A,B)
        print("mixed", e,q,T,M,regular_absent,Fraction(regular_absent,2*M))
        if 7*regular_absent < 4*M:
            n = q**3*(q**3-e)*(q*q-1)//gcd(3,q-e)
            c3 = (q*q if q%3 == 0 else
                  (3*(q-e)**2//gcd(3,q-e) if (q-e)%3 == 0 else M))
            D = n-1-(n//(3*T))*(T-1)-n//c3
            print("small Singer normalizer",e,q,n,D,Fraction(D,n),325*D-89*n)

def exceptional(p, unitary):
    # F_{p^2} in the basis (1,t); t^2=t+1, -1, 2 for p=2,3,5.
    Q = p*p
    a,b = np.arange(Q)%p, np.arange(Q)//p
    c,h = {2:(1,1),3:(-1,0),5:(2,0)}[p]
    add = ((a[:,None]+a)%p + p*((b[:,None]+b)%p)).astype(np.uint8)
    mul = (((a[:,None]*a+c*b[:,None]*b)%p) +
           p*((a[:,None]*b+b[:,None]*a+h*b[:,None]*b)%p)).astype(np.uint8)
    neg = ((-a)%p + p*((-b)%p)).astype(np.uint8)
    bar = np.arange(Q,dtype=np.uint8)
    for _ in range(p-1):
        bar = mul[bar,np.arange(Q)]
    Z = [z for z in range(1,Q) if mul[mul[z,z],z] == 1
         and (not unitary or mul[z,bar[z]] == 1)]
    scale = np.array([min(Z,key=lambda z:int(mul[z,x])) for x in range(Q)])
    def lead(v):
        return np.where(v[...,0]!=0,v[...,0],np.where(v[...,1]!=0,v[...,1],v[...,2]))
    def dot(u,v):
        x = mul[u,v]
        return add[add[x[...,0],x[...,1]],x[...,2]]
    def cross(u,v):
        i,j = [1,2,0],[2,0,1]
        return add[mul[u[...,i],v[...,j]],neg[mul[u[...,j],v[...,i]]]]
    def prodm(u,v):
        def term(k):
            return mul[u[..., :,k,None],v[...,None,k,:]]
        return add[add[term(0),term(1)],term(2)]
    def inv(u):
        a,b,c = (u[...,k,:] for k in range(3))
        return np.stack((cross(b,c),cross(c,a),cross(a,b)),axis=-1)
    weights = Q**np.arange(9,dtype=np.int64)
    def key(u):
        u = mul[scale[lead(u[..., :,0])][...,None,None],u]
        return u.reshape(u.shape[:-2]+(9,)) @ weights
    def cols(v,u,w):
        return np.stack(np.broadcast_arrays(v,u,w),axis=-1)

    V = np.array(list(product(range(Q),repeat=3)),dtype=np.uint8)
    V1 = V[dot(V,bar[V])==1] if unitary else V[1:]
    blocks = []
    for v in V1[scale[lead(V1)]==1]:
        if unitary:
            u = V1[dot(bar[v],V1)==0]
            blocks.append(cols(v,u,bar[cross(v,u)]))
        else:
            for u in V1:
                w = V[dot(cross(v,u),V)==1]
                if len(w):
                    blocks.append(cols(v,u,w))
    G = np.concatenate(blocks)
    keys = key(G)
    ix = np.argsort(keys)
    G,keys = G[ix],keys[ix]
    n = len(G)
    q,e = (p,-1) if unitary else (Q,1)
    assert n == q**3*(q**3-e)*(q*q-1)//gcd(3,q-e)
    assert np.all(keys[1:]>keys[:-1])
    def idx(u):
        k = key(u)
        j = np.searchsorted(keys,k)
        assert np.array_equal(keys[j],k)
        return j
    I = int(idx(np.eye(3,dtype=np.uint8)))
    Gi = inv(G)
    cl = np.full(n,-1,dtype=np.int32)
    sizes,orders = [],[]
    for k in range(n):
        if cl[k] != -1:
            continue
        members = np.unique(idx(prodm(prodm(Gi,G[k]),G)))
        assert np.all(cl[members]==-1)
        cl[members] = len(sizes)
        sizes.append(len(members))
        j,r = k,1
        while j != I:
            j,r = int(idx(prodm(G[j],G[k]))),r+1
        orders.append(r)
    assert sum(sizes)==n
    o = np.array(orders)[cl]
    s = int(np.flatnonzero(o==7)[0])
    S = G[s]
    rs = idx(prodm(G,S))
    cs = idx(prodm(prodm(Gi[s],G),S))
    def closure(k,cap):
        seen = np.zeros(n,dtype=bool)
        front = np.array([I])
        seen[I] = True
        count = 1
        while len(front):
            y = np.unique(np.r_[rs[front],idx(prodm(G[front],G[k]))])
            front = y[~seen[y]]
            seen[front] = True
            count += len(front)
            if count > cap:
                return None
        return frozenset(np.flatnonzero(seen)) if count==cap else None

    found = {}
    for cap in (168,2520):
        found[cap] = []
        if n%cap or n==cap:
            continue
        if cap==168:
            # Standard (2,3,7) generators: t^2=(ts)^3=[t,s]^4=1.
            k = np.flatnonzero(o==2)
            k = k[o[rs[k]]==3]
            k = k[o[idx(prodm(G[k],G[cs[k]]))]==4]
        else:
            # In A7 choose s=(1234567), t=(123). Their conjugates
            # give all adjacent 3-cycles, so s,t generate A7.
            k = np.flatnonzero(o==3)
            k = k[(o[rs[k]]==7) & (o[idx(prodm(Gi[k],S))]==5)]
            u = cs[cs[cs[k]]]
            k = k[idx(prodm(G[k],G[u]))==idx(prodm(G[u],G[k]))]
        done = set()
        for x in k:
            if x in done:
                continue
            j = x
            for _ in range(7):
                done.add(j)
                j = cs[j]
            H = closure(x,cap)
            if H is None:
                continue
            done.update(H.intersection(k))
            found[cap].append(H)
            hit = set(cl[list(H)])
            miss = Counter((orders[j],sizes[j]) for j in range(len(sizes)) if j not in hit)
            D = sum(z*m for (_,z),m in miss.items())
            print("G,H,degree",e,q,cap,n//cap,"generators (field digits)",
                  S.tolist(),G[x].tolist(),"missing (order,size):multiplicity",
                  sorted(miss.items()),"D,n,delta,margin",D,n,Fraction(D,n),325*D-89*n,
                  flush=True)
        print("subgroups through fixed Singer",e,q,cap,len(found[cap]),flush=True)
    if found[2520]:
        print("A7 overgroups per 168 subgroup",
              [sum(H<K for K in found[2520]) for H in found[168]])

for p,unitary in [(2,False),(3,True),(5,True)]:
    exceptional(p,unitary)
```
