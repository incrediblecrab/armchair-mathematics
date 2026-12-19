```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import tempfile
from pathlib import Path
w = Path("/tmp/ew12-replacement-l3amims1")
if not w.is_dir():
    w = Path(tempfile.mkdtemp(prefix="ew12-group-"))
print("workspace", w, "previous enumeration present", (w/"hard-saturated.rows").exists(), flush=True)

src = r'''
import itertools
import json
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.linalg import cho_factor, cho_solve, solve
from scipy.special import logsumexp

n, d = 12, 24
g = 0.75
I, J = np.triu_indices(d)
m = len(I)
s = 1.0 + (I != J)
di = np.arange(d)
rng = np.arange(1 << n)
U = ((rng[:, None] >> np.arange(n)) & 1).astype(float)
eye = np.eye(d)
pairs = list(itertools.combinations(range(n), 2))

def decode(h):
    rows = [0]*n
    for k,(i,j) in enumerate(pairs):
        if h >> k & 1:
            rows[i] |= 1 << j
            rows[j] |= 1 << i
    return rows

def encode(rows):
    return sum(((rows[i] >> j) & 1) << k for k,(i,j) in enumerate(pairs))

def dictionary(rows, grouped):
    # G is any spanning subgraph of H that fails both budget partitions.
    # H with only row/column i replaced by G's actual neighborhood must
    # still fail both, by downward closure of each partition certificate.
    om = np.zeros(1 << n, dtype=np.int8)
    for k in range(1,1 << n):
        low = k & -k
        j = low.bit_length()-1
        tail = k ^ low
        om[k] = max(om[tail], 1+int(om[tail & rows[j]]))
    assert om[-1] == 4
    idx, masks = [], []
    for i, a in enumerate(rows):
        opts = rng[(rng & a) == rng] if grouped else np.array([a])
        full = (1 << n)-1-(1 << i)
        for p,q in ((1,3),(2,2)):
            parts = rng[((rng & full)==rng) & (om <= p) & (om[rng ^ full] <= q)]
            for left in parts:
                right = int(left) ^ full
                opts = opts[(om[opts & left] >= p) & (om[opts & right] >= q)]
        assert a in opts, "parent already has a budget partition"
        idx.extend([i]*len(opts))
        masks.extend(opts)
    idx = np.array(idx)
    masks = np.array(masks)
    V = np.zeros((len(idx),d))
    V[np.arange(len(idx)),idx] = 1
    V[:,n:] = U[masks]
    legal = [rng[((rng & (1 << i))==0) & (om <= 3)] for i in range(n)]
    return idx, masks, V, legal

def vec(M):
    return M[I,J]
def mat(z):
    M = np.empty((d,d))
    M[I,J] = M[J,I] = z
    return M

def logdethess(P):
    return s[:,None]*(P[I[:,None],I]*P[J[:,None],J] +
                      (I != J)*P[I[:,None],J]*P[J[:,None],I])

def buildK(cuts):
    # K has off-diagonal block (diag(b) - sum sigma*c*u*e_i')/2.
    # Its bottom block is diag(y), with sum y = 1 + sum c.
    k = 2*n-1+len(cuts)
    L = np.zeros((m,k))
    K0 = np.zeros((d,d))
    K0[-1,-1] = 1.
    for j in range(k):
        K = np.zeros((d,d))
        if j<n:
            K[j,n+j] = K[n+j,j] = .5
        elif j<2*n-1:
            K[j,j] = 1.
            K[-1,-1] = -1.
        else:
            i,h,sign = cuts[j-(2*n-1)]
            K[:n,n+i] = K[n+i,:n] = -.5*sign*U[h]
            K[-1,-1] = 1.
        L[:,j] = vec(K)
    return vec(K0), L

def pd_int(A):
    B = [[int(v) for v in row] for row in A]
    prev = 1
    for i in range(len(B)):
        piv = B[i][i]
        if piv <= 0:
            return False
        for j in range(i+1,len(B)):
            for k in range(j,len(B)):
                num = piv*B[j][k]-B[i][j]*B[i][k]
                assert num % prev == 0
                B[j][k] = num//prev
        prev = piv
    return True

def exact(z, cuts, idx, masks, V, root, tag):
    den = 1 << 35
    D = np.rint(mat(z[:m])*den).astype(np.int64)
    par = np.rint(z[m:-1]*den).astype(np.int64)
    b = par[:n]
    c = par[2*n-1:]
    if min(b)<0 or any(c<0):
        return None
    y = np.r_[par[n:2*n-1], den+c.sum()-par[n:2*n-1].sum()]
    K2 = np.zeros((d,d),dtype=np.int64)
    K2[n+np.arange(n),n+np.arange(n)] = 2*y
    for i in range(n):
        K2[i,n+i] = K2[n+i,i] = b[i]
    for (i,h,sign),v in zip(cuts,c):
        for j in range(n):
            if h >> j & 1:
                K2[j,n+i] -= sign*v
                K2[n+i,j] -= sign*v
    # Avoid fixed-width overflow in the exact quadratic-form check.
    if max(map(abs,D.flat)) > (1 << 51) or max(map(abs,K2.flat)) > (1 << 54):
        return None
    if not pd_int(D) or not pd_int(2*D-K2):
        return None
    vi = V.astype(np.int64)
    costs = 4*((vi @ D)*vi).sum(axis=1)-3*b[idx]
    ub = Fraction(int(costs.max()),4*den)
    if ub <= Fraction(9,16):
        packet = dict(den=den, D=D[I,J].tolist(), b=b.tolist(), y=y.tolist(),
                      cuts=[list(map(int,k))+[int(v)] for k,v in zip(cuts,c)],
                      bound=str(ub))
        (root/("proof-"+tag+".json")).write_text(json.dumps(packet,separators=(",",":")))
    return ub

def stage(idx,V,cuts,mu_seq,root,tag,masks,warm=None):
    k0,L = buildK(cuts)
    k = L.shape[1]
    # slack t + 3 b_i/4 - v'Dv ; each dictionary atom is v=(e_i,a).
    C = np.zeros((len(idx),m+k+1))
    C[:,:m] = -s*V[:,I]*V[:,J]
    C[np.arange(len(idx)),m+idx] = g
    C[:,-1] = 1
    pos = np.r_[np.arange(m,m+n), np.arange(m+2*n-1,m+k)]
    if warm is None:
        z = np.zeros(m+k+1)
        z[:m] = vec(eye)
        z[m:m+n] = .1
        z[m+n:m+2*n-1] = 1/n
        z[m+2*n-1:-1] = .00001
    else:
        z = np.r_[warm[:-1], np.full(m+k+1-len(warm),.000001), warm[-1]]
        z[:m] += .001*vec(eye)
    z[-1] += max(0., .01-(C @ z).min())

    def evaluate(z,mu,derivatives=False):
        D = mat(z[:m])
        R = D-mat(k0+L@z[m:-1])
        sl = C@z
        if sl.min()<=0 or z[pos].min()<=0:
            return None
        try:
            a = cho_factor(D,lower=True,check_finite=False)
            b = cho_factor(R,lower=True,check_finite=False)
        except np.linalg.LinAlgError:
            return None
        f = z[-1]-mu*(np.log(sl).sum()+np.log(z[pos]).sum()+
                      2*np.log(a[0].diagonal()).sum()+2*np.log(b[0].diagonal()).sum())
        if not derivatives:
            return f
        P = cho_solve(a,eye,check_finite=False)
        Q = cho_solve(b,eye,check_finite=False)
        A = C/sl[:,None]
        grad = -A.sum(axis=0)
        grad[-1] += 1/mu
        grad[pos] -= 1/z[pos]
        grad[:m] -= s*vec(P+Q)
        grad[m:-1] += L.T@(s*vec(Q))
        H = A.T@A
        H[pos,pos] += 1/z[pos]**2
        B = logdethess(Q)
        H[:m,:m] += logdethess(P)+B
        BL = B@L
        H[:m,m:-1] -= BL
        H[m:-1,:m] -= BL.T
        H[m:-1,m:-1] += L.T@BL
        return f,grad,H,mu*Q

    last = None
    for mu in mu_seq:
        for iteration in range(70):
            out = evaluate(z,mu,True)
            if out is None:
                raise RuntimeError("interior initialization failed")
            f,grad,H,Z = out
            try:
                dz = cho_solve(cho_factor(H,lower=True,check_finite=False),
                               -grad,check_finite=False)
            except np.linalg.LinAlgError:
                scale = np.sqrt(np.diag(H))
                dz = np.linalg.lstsq(H/scale[:,None]/scale,-grad/scale,rcond=2e-15)[0]/scale
            dec = -grad@dz
            if dec < 2e-7:
                break
            step = 1.
            for ls in range(52):
                trial = z+step*dz
                val = evaluate(trial,mu)
                if val is not None and val <= f-0.01*mu*step*dec:
                    z = trial
                    break
                step *= .5
            else:
                break
        if z[-1]<.564:
            last = exact(z,cuts,idx,masks,V,root,tag)
            if last is not None and last<=Fraction(9,16):
                return z,Z,last
    return z,evaluate(z,mu_seq[-1],True)[3],last

def run(rows, grouped, root):
    idx,masks,V,legal = dictionary(rows,grouped)
    tag = hex(encode(rows))[2:]+("-group" if grouped else "-single")
    cuts = []
    warm = None
    print(tag,"admissible columns",len(idx),flush=True)
    for phase in range(4):
        seq = ([.002,.0003,.00004,.000006,.0000008,.0000001]
               if not phase else [.00002,.000003,.0000004,.00000006])
        z,Z,ub = stage(idx,V,cuts,seq,root,tag,masks,warm)
        print("phase",phase,"active dictionary of replacement cuts",len(cuts),
              "numerical upper",round(z[-1],9),"exact upper",str(ub),flush=True)
        if ub is not None and ub <= Fraction(9,16):
            return
        R = Z[:n,n:]
        F = Z[-1,-1]
        new = []
        for i in range(n):
            ids = legal[i]
            scores = U[ids]@R[:,i]
            for j in np.argsort(-abs(scores))[:4]:
                key = (i,int(ids[j]),1 if scores[j]>=0 else -1)
                if abs(scores[j])>F+1e-5 and key not in cuts:
                    new.append(key)
        if not new:
            print("no separated new replacement cuts",flush=True)
            return
        cuts.extend(new)
        warm = z
'''
(w/"group.py").write_text(src)
ns = {}
exec(compile(src,"group.py","exec"),ns)

import time
start = time.monotonic()
sample = [0x2f78db7ee1dbddeef, 0x8bffffbf3f7fba, 0x88beffdbf7f7fbc]
if (w/"hard-saturated.rows").exists():
    lines = (w/"hard-saturated.rows").read_text().splitlines()
    sample += [ns["encode"](list(map(int,lines[j].split()))) for j in (187,534,926,1068)]
for h in sample:
    if time.monotonic()-start>210:
        break
    ns["run"](ns["decode"](h),True,w)
    print("seconds elapsed",round(time.monotonic()-start,2),flush=True)
```
