```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import itertools
from collections import Counter
import numpy as np

# Every template actually tested uses integer Bloch numerators of length L.
# Floating-point iteration only proposes templates; it never certifies one.
L = 65
G = np.array([(a,b,c) for a in range(-L,L+1) for b in range(-L,L+1)
              for c in {int(np.sqrt(max(0,L*L-a*a-b*b))),
                        -int(np.sqrt(max(0,L*L-a*a-b*b)))}
              if a*a+b*b+c*c == L*L], dtype=int)
s = np.array(list(itertools.product((-1,1), repeat=4)))
I = np.eye(2)
P = [np.array([[0,1],[1,0]]), np.array([[0,-1j],[1j,0]]), np.diag([1,-1])]
B = np.array([[[np.kron(a.T,np.kron(b,I) if i==0 else np.kron(I,b))
                for b in P] for a in P] for i in range(2)])
Br, Bi = B.real.astype(int), B.imag.astype(int)
eye8 = np.eye(8,dtype=int)
rng = np.random.default_rng(413207)

def unit(x):
    return x / np.maximum(1e-100,np.linalg.norm(x,axis=-1,keepdims=True))

def snap(x):
    return G[np.argmax(x.reshape(-1,3) @ G.T,axis=1)].reshape(x.shape)

def exact_psd(re,im):
    # Realification, then fraction-free symmetric elimination. A zero diagonal
    # with a nonzero off-diagonal gives a negative 2-by-2 principal minor.
    A = np.block([[re,-im],[im,re]]).astype(object)
    old, rank = 1, 0
    while len(A):
        p = A[0,0]
        if p < 0 or (p == 0 and np.any(A[0,1:] != 0)):
            return False, None
        if p:
            A = (p*A[1:,1:] - A[1:,0,None]*A[None,0,1:]) // old
            old, rank = p, rank+1
        else:
            A = A[1:,1:]
    return True, rank//2

def inspect(r,o):
    R,O = snap(r),snap(o)
    C = np.einsum("ga,igb->iab",s.T@R,O)
    hr = np.einsum("iab,iabuv->iuv",C,Br)
    hi = np.einsum("iab,iabuv->iuv",C,Bi)
    # H_i=(hr_i+i hi_i)/(16 L^2); beta_4=3/2.
    for den,num in [(2,1)]+[(16,j) for j in range(17) if j!=8]:
        re = (24*L*L*den)*eye8-num*hr[0]-(den-num)*hr[1]
        im = -num*hi[0]-(den-num)*hi[1]
        ok,rank = exact_psd(re,im)
        if ok:
            return (num,den,rank)
    print("NO GRID SEPARATOR; not yet a hit",R.tolist(),O.tolist(),flush=True)
    return ("unresolved",)

z = np.array([0.,0.,1.])
o0 = np.tile(z,(2,4,1))
r0 = np.where((s.sum(1)>=0)[:,None],z,-z)
print("dictionary size",len(G),"classical anchor (t numerator, denominator, slack rank)",
      inspect(r0,o0),flush=True)

counts = Counter()
for seed in range(72):
    r = unit(rng.normal(size=(16,3)))
    o = unit(rng.normal(size=(2,4,3)))
    if seed%3==1:
        ties = s.sum(1)==0
        r[~ties] = np.sign(s.sum(1)[~ties,None])*z
        o = unit(o0+10**rng.uniform(-1.7,-0.15)*o)
    if seed%3==2:
        o[1] = o[0]
    for step in range(65):
        if step in (0,4,16,64):
            counts[(step,inspect(r,o))] += 1
        d = s.T@r/16
        h = np.einsum("ga,igb,iabuv->uv",d,o,B)/2
        w = np.linalg.eigh(h)[1][:,-1]
        T = np.einsum("u,iabuv,v->iab",w.conj(),B,w).real
        grad = s @ np.einsum("iab,igb->ga",T,o)
        r = np.where(np.linalg.norm(grad,axis=1,keepdims=True)>1e-12,unit(grad),r)
        grad = np.einsum("ga,iab->igb",s.T@r,T)
        o = np.where(np.linalg.norm(grad,axis=2,keepdims=True)>1e-12,unit(grad),o)
print("exact separator counts by iteration")
for key,val in sorted(counts.items(),key=str):
    print(key,val)
```
