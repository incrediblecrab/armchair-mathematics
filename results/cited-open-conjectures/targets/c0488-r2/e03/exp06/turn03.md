```python
from itertools import product, combinations_with_replacement
from collections import Counter, defaultdict
from functools import reduce
from math import lcm
import numpy as np
import tempfile, os

# Work in the invariant quotient, so the 16 orbit representatives need
# not be rational, nor even individually Frobenius-stable.
E = [1]
for _ in range(14):
    a = E[-1] << 1
    E.append(a ^ (0x13 if a & 16 else 0))
L = {v:i for i,v in enumerate(E)}
M = np.array([[E[(L[a]+L[b])%15] if a and b else 0 for b in range(16)]
              for a in range(16)],dtype=np.uint8)
inv = np.array([0]+[E[-L[v]%15] for v in range(1,16)],dtype=np.uint8)

def rref(A):
    A = A.copy()
    p = []
    for j in range(A.shape[1]):
        k = len(p)
        z = np.flatnonzero(A[k:,j])
        if not len(z): continue
        i = k+z[0]
        A[[k,i]] = A[[i,k]]
        A[k] = M[inv[A[k,j]],A[k]]
        c = A[:,j].copy()
        c[k] = 0
        A ^= M[c[:,None],A[k]]
        p.append(j)
        if len(p)==len(A): break
    return A,p

def mm(A,B):
    return np.bitwise_xor.reduce(M[A[:,:,None], B[None,:,:]],axis=1)

zero = (0,0,0,0)
def mon(inds):
    return tuple(inds.count(i) for i in range(1,5))
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def wt(a):
    return sum((i+1)*v for i,v in enumerate(a))%5

# Degree <=9 in x1,...,x4 means degree exactly 9 after padding by x0.
allm = sorted((a for a in product(range(10),repeat=4) if sum(a)<=9),
              key=lambda a:(-sum(a),a))
cols = [[a for a in allm if wt(a)==w] for w in range(5)]
index = [{a:i for i,a in enumerate(C)} for C in cols]
F = [[mon((i,i,(w-2*i)%5)) for i in range(5)] for w in range(1,5)]
base,edit = [],[]
for w in range(5):
    rows = []
    changes = []
    for j in range(4):
        for a in allm:
            if sum(a)>6 or (wt(a)+j+1)%5 != w: continue
            row = np.zeros(len(cols[w]),dtype=np.uint8)
            for i,b in enumerate(F[j]):
                c = index[w][add(a,b)]
                row[c] ^= 1
                if i==2*(j+1)%5:
                    changes.append((len(rows),c,j))
            rows.append(row)
    base.append(np.array(rows))
    edit.append(np.array(changes).T)

# Polynomial arithmetic for squarefreeness and factor degrees over F16.
def trim(f):
    while len(f) and not f[-1]: f=f[:-1]
    return f
def rem(f,g):
    f = trim(f.copy())
    while len(f)>=len(g):
        f[-len(g):] ^= M[M[f[-1],inv[g[-1]]],g]
        f = trim(f)
    return f
def gcd(f,g):
    while len(g): f,g = g,rem(f,g)
    return M[inv[f[-1]],f]
def square(f,g):
    u = np.zeros(2*len(f)-1,dtype=np.uint8)
    u[::2] = M[f,f]
    return rem(u,g)
def pattern(f):
    diff = f[1:].copy()
    diff[1::2] = 0
    if len(gcd(f,trim(diff)))!=1: return None
    t = np.array([0,1],dtype=np.uint8)
    q = t
    degs = []
    for k in range(1,len(f)):
        for _ in range(4): q = square(q,f)
        h = np.zeros(max(2,len(q)),dtype=np.uint8)
        h[:2] ^= t
        h[:len(q)] ^= q
        n = len(gcd(f,trim(h)))-1-sum(d for d in degs if k%d==0)
        assert n>=0 and n%k==0
        degs += [k]*(n//k)
        if sum(degs)==len(f)-1: break
    assert sum(degs)==len(f)-1
    return tuple(degs)

mons = list(combinations_with_replacement(range(5),4))
def host(lam):
    normal, basis = [],[]
    for w in range(5):
        A = base[w].copy()
        i,j,k = edit[w]
        A[i,j] = np.array(lam,dtype=np.uint8)[k]
        A,p = rref(A)
        non = sorted(set(range(len(cols[w])))-set(p))
        b = [cols[w][c] for c in non]
        if len(b)!=(17 if w==0 else 16) or any(sum(a)==9 for a in b):
            return "degree/infinity screen",None
        N = np.zeros((len(cols[w]),len(b)),dtype=np.uint8)
        N[non] = np.eye(len(b),dtype=np.uint8)
        N[p] = A[:len(p),non]
        basis.append(b)
        normal.append(N)
    # No surviving degree-nine leading terms: x0=0 is empty; Bézout
    # applies in the affine chart. T=x1^5 is invariant.
    T = np.eye(17,dtype=np.uint8)
    for w in range(5):
        mat = normal[(w+1)%5][[index[(w+1)%5][add(a,(1,0,0,0))]
                                for a in basis[w]]]
        T = mm(T,mat)
    v = normal[0][index[0][zero]][None,:]
    K = []
    for k in range(18):
        K.append(v[0])
        v = mm(v,T)
    K = np.array(K)
    aug,p = rref(np.column_stack((K[:17],np.eye(17,dtype=np.uint8))))
    if p[:17]!=list(range(17)): return "x1^5 not separating/cyclic",None
    Ki = aug[:,17:]
    f = np.append(mm(K[17:18],Ki)[0],np.uint8(1))
    assert f[0]==0
    pat = pattern(f)
    if pat is None: return "nonreduced",None
    pat = list(pat)
    pat.remove(1)  # fixed point
    assert sum(pat)==16 and f[1]!=0
    # f(T)/T has the 16 free orbits as its roots. Evaluate quartics
    # multiplied by x1^((-w) mod 5), constant nonzero row scaling.
    out = []
    for w in range(5):
        exps = [add(mon(u),((-w)%5,0,0,0)) for u in mons if sum(u)%5==w]
        out.append(mm(normal[0][[index[0][a] for a in exps]],Ki))
    return "certified",(tuple(pat), f[1:], np.array(out))

def canon(p):
    conj=[]
    for _ in range(4):
        for k in range(1,5):
            conj.append(tuple(p[k*i%5-1] for i in range(1,5)))
        p=tuple(int(M[v,v]) for v in p)
    return min(conj)

# All F4-valued cases up to symmetry, all two-value patterns in
# {1,a}, all constant parameters, plus 120 reproducible generic probes.
params = {canon(p) for p in product((1,6,7),repeat=4)}
for a in range(1,16):
    params.update(canon(p) for p in product((1,a),repeat=4))
rng = np.random.default_rng(41309)
params.update(canon(tuple(map(int,p))) for p in rng.integers(1,16,(120,4)))
stats = Counter()
cert = []
for p in sorted(params):
    status,data = host(p)
    stats[status]+=1
    if data: cert.append((p,*data))
print("parameter representatives:",len(params),"screens:",dict(stats))
print("orbit splitting-field degrees over F16:",
      sorted(Counter(lcm(*pat) for p,pat,g,B in cert).items()))
cert.sort(key=lambda t:(lcm(*t[1]),t[0]))
print("smallest splitting fields (lambda, orbit factor degrees):",
      [(p,pat) for p,pat,g,B in cert[:15]])
if cert:
    path = os.path.join(tempfile.mkdtemp(prefix="orbit5-"),"invariants.npz")
    np.savez_compressed(path, params=np.array([p for p,pat,g,B in cert]),
                        deg=np.array([lcm(*pat) for p,pat,g,B in cert]),
                        g=np.array([g for p,pat,g,B in cert]),
                        B=np.array([B for p,pat,g,B in cert]))
    print("orbit polynomials and 5x14 quartic coefficient vectors saved:",path)
    p,pat,g,B=cert[0]
    print("portable first host:",p,"g:",g.tolist())
    print("B (one hex digit per coefficient, constant term first):",
          [["".join(format(int(x),"x") for x in row) for row in block] for block in B])
```
