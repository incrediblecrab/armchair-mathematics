```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
from itertools import product
from math import isqrt, comb
from collections import Counter
import numpy as np

L = 65
G = []
for a,b in product(range(-L,L+1), repeat=2):
    v = L*L-a*a-b*b
    if v >= 0 and isqrt(v)**2 == v:
        G.extend((a,b,c) for c in sorted({isqrt(v),-isqrt(v)}))
G = np.array(G)
P = [np.array([[0,1],[1,0]]), np.array([[0,-1j],[1j,0]]), np.diag([1,-1])]
E = np.eye(2)
B = np.array([[[np.kron(a.T,np.kron(b,E) if i==0 else np.kron(E,b))
                for b in P] for a in P] for i in range(2)])
Br,Bi = B.real.astype(int),B.imag.astype(int)
Z = np.array([0.,0.,1.])
s = np.array(list(product((-1,1), repeat=3)))
K = np.array([np.column_stack([np.full(8,k),s]) for k in (1,3)])
rng = np.random.default_rng(324661)
def unit(x):
    return x/np.maximum(np.linalg.norm(x,axis=-1,keepdims=True),1.e-100)
def update(g,old):
    return np.where(np.linalg.norm(g,axis=-1,keepdims=True)>1.e-12,unit(g),old)
def snap(x):
    return G[np.argmax(x.reshape(-1,3)@G.T,axis=1)].reshape(x.shape)
def psd(A):
    A = A.astype(object)
    old,rank = 1,0
    while len(A):
        p = A[0,0]
        if p<0 or (p==0 and np.any(A[0,1:]!=0)):
            return -1
        if p:
            A = (p*A[1:,1:] - A[1:,0,None]*A[None,0,1:])//old
            old,rank = p, rank+1
        else:
            A = A[1:,1:]
    return rank//2
def realify(c):
    re = np.einsum("iab,iabuv->uv",c,Br)
    im = np.einsum("iab,iabuv->uv",c,Bi)
    return np.block([[re,-im],[im,re]])

# With u=m-1, q=u/(u+4), d0_tail/p=u-6q.
# F(u) = 8 L^2 (u+4) [beta I-(H1+H2)/2]/p = A*u^2+B0*u+C.
# C PSD handles m=1. F(2), F'(2), A PSD together handle EVERY m>=3.
I = 8*L*L*np.eye(16,dtype=int)
def coefficients(R,O):
    Ds = np.einsum("hsg,hsa->hga",K,R)
    H,J = [realify(np.einsum("ga,igb->iab",d,O)) for d in Ds]
    cc = np.zeros((2,3,3),dtype=int)
    cc[:,2,:] = 4*L*O[:,0,:]
    D = realify(cc)
    return I-D, 7*I+2*D-H-J, 12*I-4*H

def matrices(r,o,m):
    u = m-1
    q = u/(u+4)
    d = np.einsum("h,hsg,hsa->ga",[.25,q*.25],K,r)
    d[0] += (u-6*q)*Z
    h = np.einsum("ga,igb,iabuv->uv",d,o,B)/2
    w = np.linalg.eigh(h)[1][:,-1]
    T = np.einsum("u,iabuv,v->iab",w.conj(),B,w).real
    return d,T

# Verify probability identities directly, including both endpoints m=1,3.
for m in range(1,100,2):
    pnum = comb(m,(m+1)//2)
    beta_num = (m+3)*comb(m+2,(m+2)//2)
    assert beta_num == 4*(m+2)*pnum
    assert sum(abs(2*j-m)*comb(m,j) for j in range(m+1))==(m+1)*pnum
    assert (comb(m,(m+3)//2) if m>=3 else 0)*(m+3)==(m-1)*pnum

stats = Counter()
targets = (1,3,5,9,17,65,257)
fail = None
for m,seed in product(targets,range(35)):
    r = unit(rng.normal(size=(2,8,3)))
    o = unit(rng.normal(size=(2,4,3)))
    if seed%5 in (1,2):
        v = K.sum(axis=-1,keepdims=True)
        eps = 10.**rng.uniform(-1.85,-.15)
        r = np.where(v==0,r,unit(np.sign(v)*Z+eps*r))
        o = unit(Z+eps*o)
    if seed%5==3:
        o[1] = o[0]
    if seed%5==4:
        o[0] = unit(Z+.07*o[0])
    for step in range(46):
        if step in (0,5,45):
            R,O = snap(r),snap(o)
            A,B0,C = coefficients(R,O)
            ranks = (psd(C),psd(4*A+2*B0+C),psd(4*A+B0),psd(A))
            stats[(step,ranks)] += 1
            if min(ranks)<0 and fail is None:
                fail = (m,step,ranks,R.tolist(),O.tolist())
        _,T = matrices(r,o,m)
        v = np.einsum("iab,igb->ga",T,o)
        r = update(K@v,r)
        d,_ = matrices(r,o,m)
        o = update(np.einsum("ga,iab->igb",d,T),o)

for step in (0,5,45):
    hist = Counter({r:val for (st,r),val in stats.items() if st==step})
    print("step",step,"all-odd-m certificates",sum(v for r,v in hist.items() if min(r)>=0),
          "/",sum(hist.values()),"rank patterns",sorted(hist.items()))
if fail is not None:
    print("first incomplete coefficient certificate (not a hit):",fail)
```
