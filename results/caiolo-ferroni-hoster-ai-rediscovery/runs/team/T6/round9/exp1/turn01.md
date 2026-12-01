```python
import numpy as np
from itertools import combinations
from fractions import Fraction
from scipy.sparse import csr_matrix

q = 5
def digits(n, d):
    return ((np.asarray(n, dtype=np.int32)[..., None] //
             (5 ** np.arange(d, dtype=np.int32))) % 5)
def encode(M):
    d = M.shape[-2] * M.shape[-1]
    return M.reshape(M.shape[:-2] + (d,)) @ (5 ** np.arange(d, dtype=np.int32))
def rrefs(n, d):
    for piv in combinations(range(n), d):
        pos = [(i,j) for i in range(d) for j in range(piv[i]+1,n) if j not in piv]
        ds = digits(np.arange(5**len(pos)), len(pos))
        X = np.zeros((len(ds),d,n), dtype=np.int32)
        for i,j in enumerate(piv):
            X[:,i,j] = 1
        for z,(i,j) in enumerate(pos):
            X[:,i,j] = ds[:,z]
        yield piv, X
def complement(piv):
    return [j for j in range(3) if j not in piv]
def quotient(g, srcfree, dstpiv, dstfree, dst):
    rows = g.take(srcfree, axis=-2)
    return (rows.take(dstfree, axis=-1) -
            rows.take(dstpiv, axis=-1) @ dst[:,dstfree]) % 5
def unique_actions(x):
    return x[:1] if x.shape[1] == 0 else np.unique(x, axis=0)

V = digits(np.arange(125), 3)
units = V[(V*V).sum(axis=1)%5 == 1]
O = np.array([[x,y,z] for x in units for y in units if x@y%5 == 0
              for z in units if x@z%5 == y@z%5 == 0], dtype=np.int32)
assert len(O) == 240
assert np.all((O @ O.transpose(0,2,1))%5 == np.eye(3,dtype=int))

# For every ternary subspace, tabulate transport to its orbit representative
# both on the subspace and on the ambient quotient.
small, types = {}, []
for d in range(4):
    spaces = [(list(piv), X) for piv,batch in rrefs(3,d) for X in batch]
    for piv,P in spaces:
        if (d,int(encode(P))) in small:
            continue
        pid = len(types)
        free = complement(piv)
        images = (P @ O)%5
        stab = None
        mult = 0
        for px,X in spaces:
            L = images.take(px, axis=-1)
            hits = np.flatnonzero(((L @ X)%5 == images).all(axis=(1,2)))
            if not len(hits):
                continue
            j = hits[0]
            key = (d,int(encode(X)))
            assert key not in small
            fx = complement(px)
            small[key] = (pid,L[j],quotient(O[j].T,fx,piv,free,P),fx)
            mult += 1
            if np.array_equal(X,P):
                stab = (unique_actions(L[hits]),
                        unique_actions(quotient(O[hits],free,piv,free,P)))
        assert stab is not None
        types.append((P,free,*stab,mult))
assert len(small) == 64 and len(types) == 8

# U is specified by its first projection P, vertical kernel K, and
# a graph matrix P -> F_5^3/K. Enumerate stabilizer double orbits of matrices.
reps = [[] for _ in range(7)]
sizes = [[] for _ in range(7)]
labels = {}
for pid,(P,_,left,_,pmult) in enumerate(types):
    p = len(P)
    for kid,(K,free,_,right,kmult) in enumerate(types):
        k,h = len(K),len(free)
        r = p+k
        table = np.full(5**(p*h),-1,dtype=np.int32)
        labels[pid,kid] = table
        start = len(reps[r])
        hp = 5**np.arange(h,dtype=np.int32)
        rp = 5**(h*np.arange(p,dtype=np.int32))
        if p*h:
            post = ((digits(np.arange(5**h),h) @ right)%5) @ hp
        for n in range(len(table)):
            if table[n] >= 0:
                continue
            M = digits(n,p*h).reshape(p,h)
            idx = len(reps[r])
            if p*h:
                rowcodes = ((left @ M)%5) @ hp
                orbit = post[:,rowcodes] @ rp
                assert np.all(table[orbit] == -1)
                table[orbit] = idx
            else:
                table[n] = idx
            U = np.zeros((r,6),dtype=np.int32)
            U[:p,:3], U[p:,3:] = P,K
            U[:p,3:][:,free] = M
            reps[r].append((p,U))
        assert np.all(table >= start)
        sizes[r].extend((np.bincount(table-start)*pmult*kmult).tolist())

nr = list(map(len,reps))
print("orbit counts:",nr,"ambient counts:",list(map(sum,sizes)),flush=True)
assert nr[1] == nr[5] == 19 and nr == nr[::-1]

# An RREF matrix times an RREF basis remains RREF. Hence each hyperplane
# in a representative can be decoded without Gaussian elimination.
def classify(W,p):
    k = W.shape[1]-p
    pc,kc = encode(W[:,:p,:3]),encode(W[:,p:,3:])
    radix = 5**9
    keys = pc.astype(np.int64)*radix + kc
    out = np.empty(len(W),dtype=np.int32)
    for z in np.unique(keys):
        i,j = divmod(int(z),radix)
        pid,L,_,_ = small[p,i]
        kid,_,R,free = small[k,j]
        sel = (keys == z)
        M = W[sel,:p,3:][:,:,free]
        out[sel] = labels[pid,kid][encode((L @ M @ R)%5)]
    return out

C = {}
for j in range(1,7):
    adj = np.zeros((nr[j],nr[j-1]),dtype=np.int64)
    hypers = list(rrefs(j,j-1))
    for ix,(p,U) in enumerate(reps[j]):
        for piv,H in hypers:
            ids = classify((H @ U)%5,sum(t<p for t in piv))
            np.add.at(adj[ix],ids,1)
    C[j,j-1] = adj
    for i in range(j-2,-1,-1):
        m = adj @ C[j-1,i]
        divisor = (5**(j-i)-1)//4
        assert np.all(m%divisor == 0)
        C[j,i] = m//divisor
    for i in range(j):
        assert np.all(C[j,i].sum(axis=1) == sum(sizes[i]) if j==6
                      else C[j,i].sum(axis=1) == C[j,i][0].sum())
for j in range(6):
    assert C[6,j].tolist() == [sizes[j]]

def sc(z):
    return 0 if z==0 else 1 if z in (1,4) else 2
fib,cell = [],[]
for _,U in reps[1]:
    u,v = U[0,:3],U[0,3:]
    a,b = int(u@u)%5,int(v@v)%5
    fib.append(a*pow(b,-1,5)%5 if b else 5 if a else 6)
    cell.append(3*sc(a)+sc((a+b)%5))
fsizes = [sum(n for n,f in zip(sizes[1],fib) if f==i) for i in range(7)]
assert fsizes == [625,650,600,600,650,625,156]
spec = [('F',m) for m in range(1,128)] + [('S',m) for m in range(1,512)]
N = len(spec)
points = np.array([[(m >> c)&1 for c in (fib if kind=='F' else cell)]
                   for kind,m in spec],dtype=np.int64).T.copy()
npnt = [np.zeros((1,N),dtype=np.int64),points]
keep = [np.ones((1,N),dtype=bool),points.astype(bool)]
for j in range(2,7):
    ns = C[j,1] @ points
    keep.append(np.stack([ns[i] > npnt[j-1][row>0].max(axis=0)
                          for i,row in enumerate(C[j,j-1])]))
    npnt.append(ns)
assert keep[6].all()
print("fibre sizes:",fsizes,"all",N,"rank six",flush=True)

# Flag counts for all 32 internal-rank subsets, followed by Boolean inversion.
S = {key:csr_matrix(m) for key,m in C.items()}
dp = {0:np.ones((1,N),dtype=np.int64)}
flag = [dp[0][0]]
for mask in range(1,32):
    j = mask.bit_length()
    lower = mask ^ (1<<(j-1))
    i = lower.bit_length()
    dp[mask] = keep[j]*(S[j,i] @ dp[lower])
    flag.append((S[6,j] @ dp[mask])[0])
beta = np.stack(flag)
for bit in (1,2,4,8,16):
    for m in range(32):
        if m&bit:
            beta[m] -= beta[m^bit]
assert beta.min() >= 0
gamma = np.zeros((3,N),dtype=np.int64)
for s in range(16):
    if not (s & (s<<1)):
        gamma[s.bit_count()] += beta[31^s]

# Check the constant coefficient separately by lattice Mobius recursion.
mu = [dp[0]]
for j in range(1,7):
    mu.append(-keep[j].astype(np.int64)*sum(S[j,i] @ mu[i] for i in range(j)))
assert np.array_equal(mu[6][0],gamma[0])
assert gamma[0,126] == gamma[0,-1] == 5**15

abc = [tuple(map(int,v)) for v in gamma.T]
assert all(min(v)>0 for v in abc)
delta = [b*b-4*a*c for a,b,c in abc]
ratio = [Fraction(4*a*c,b*b) for a,b,c in abc]
keys = [col.tobytes() for col in points.T]
skeys = set(keys[127:])
F = list(range(127))
Sq = list(range(127,N))
new = [i for i in F if keys[i] not in skeys]
def cyl(m, coord):
    return all(len({(m>>(3*a+b))&1 for a in range(3) for b in range(3)
                    if (a,b)[coord]==c}) == 1 for c in range(3))
def summary(label,inds):
    mx = max(ratio[i] for i in inds)
    wins = [i for i in inds if ratio[i]==mx]
    md = min(delta[i] for i in inds)
    print(label,"count",len(inds),"minDelta",md,
          "minMasks",[spec[i] for i in inds if delta[i]==md],
          "maxRatio",str(mx),float(mx),"winners",
          [(spec[i],int(npnt[6][0,i]),abc[i]) for i in wins],flush=True)

summary("all fibre",F)
summary("fibre not square-class expressible",new)
summary("new/base absent",[i for i in new if not spec[i][1]&64])
summary("new/base present",[i for i in new if spec[i][1]&64])
summary("all square",Sq)
summary("A only",[i for i in Sq if cyl(spec[i][1],0)])
summary("A+B only",[i for i in Sq if cyl(spec[i][1],1)])
summary("genuinely joint",[i for i in Sq if not any(cyl(spec[i][1],d) for d in (0,1))])
print("min coefficients F and S:",gamma[:,:127].min(axis=1).tolist(),
      gamma[:,127:].min(axis=1).tolist(),"negative discriminants:",
      [(spec[i],abc[i],d) for i,d in enumerate(delta) if d<0])
```
