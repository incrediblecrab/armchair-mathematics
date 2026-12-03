```python
from fractions import Fraction
from itertools import combinations_with_replacement
import hashlib
import networkx as nx
import numpy as np
from scipy.optimize import linprog

names = r"""I?LT]^u}W I@UmfZr~_ Isiu^AX{? I]l}fbaBw IMl~fQipW IMd~fQiJW IMk|fRFx_ IMl~fQiDw IMl^fRFz? Ikl~FaNl_ IMl~fRFi_ IKk}fRF\_ IKl\fRF\_ IMd~fRFj_ IMl~fRFsO IMl~fRFho IKl~fRFTo IMl~fRDhg IMlne^gVG IMl~E^gUg I]dne]kV?""".split()
I,J = np.triu_indices(10)
one = np.ones(10,dtype=np.int64)
eye = np.eye(10,dtype=np.int64)
G = 128

def sym(a,b):
    return a[I]*b[J]+a[J]*b[I]

def gramrow(A,C):
    d,U = np.linalg.eigh((C+C.T)/2)
    Z = np.rint(G*U*np.sqrt(np.maximum(0,d))).astype(np.int64)
    K = (G**2*A+Z@Z.T)**2
    return 9*K[I,J]-4*G**4

def weightgram(A,w):
    r = np.sqrt(np.maximum(w,1e-7))
    d,U = np.linalg.eigh(r[:,None]*A*r)
    Z = U*np.sqrt(np.maximum(0,-d))/r[:,None]
    return Z@Z.T

def optimizedgram(A,Y,C):
    # Floating optimization only chooses a witness; gramrow makes it rational PSD.
    V = C.copy()
    L = max(float(Y.max()),1e-8)
    for k in range(160):
        B = V-Y*(V+A)/L
        d,U = np.linalg.eigh((B+B.T)/2)
        T = (U*np.maximum(0,d))@U.T
        V = T+(k/(k+3))*(T-C)
        C = T
    return C

def close(A):
    rows, kinds, seen = [], [], set()
    def add(r,kind):
        r = np.asarray(r,dtype=np.int64)
        key = tuple(map(int,r))
        if key not in seen and np.any(r):
            rows.append(r); kinds.append(kind); seen.add(key)
            return True
        return False

    # At a violating stationary point, 9*(1-w_i)*d_i > 4.
    # Lift X=ww^T, retaining the exact quadratic and products of its
    # supporting halfspaces. Coordinates of the LP represent X_ii, 2X_ij.
    H = list(eye)
    for a,b in [(0,1),(1,4)]:
        H.extend(9*(b-a)**2*A[i]-4*b*(b-2*a)*one-4*b*b*eye[i] for i in range(10))
    for h,k in combinations_with_replacement(H,2):
        add(sym(h,k),"H")
    for i in range(10):
        add(9*sym(one-eye[i],A[i])-8,"degree")
    add(gramrow(A,weightgram(A,one/10)),"gram")
    for it in range(40):
        R = np.stack(rows)
        scale = np.max(np.abs(R),axis=1)
        F = R / scale[:,None]
        # Maximize the smallest normalized necessary margin. A contradiction
        # is certified by an entrywise negative rational combination, not by
        # the LP status or objective.
        result = linprog(np.r_[np.zeros(55),-1.0],
                         A_ub=np.column_stack((-F,np.ones(len(F)))),
                         b_ub=np.zeros(len(F)), A_eq=[np.r_[np.ones(55),0]],
                         b_eq=[1],bounds=[(0,None)]*55+[(None,None)],method="highs")
        if not result.success:
            return ("LP failure",result.message)
        mult = [max(0,round(float(z)*(1<<65)/int(s)))
                for z,s in zip(-result.ineqlin.marginals,scale)]
        active = [(i,z) for i,z in enumerate(mult) if z]
        B = max(sum(z*int(R[i,j]) for i,z in active) for j in range(55))
        g = sum(z for i,z in active if kinds[i]=="gram")
        if B<0 or (B==0 and g):
            bound = Fraction(4,9)+Fraction(B,9*G**4*g) if g else None
            digest = hashlib.sha256(repr([(tuple(map(int,R[i])),z) for i,z in active]).encode()).hexdigest()[:16]
            return ("CLOSED",it+1,len(active),str(bound) if g else "stationarity region empty",digest)
        y = result.x[:55]
        Y = np.zeros((10,10))
        Y[I,J] = y/np.where(I==J,1,2)
        Y[J,I] = Y[I,J]
        d,U = np.linalg.eigh(Y)
        changed = False
        for v in U[:,d < -1e-9].T:
            a = np.rint(128*v/max(abs(v))).astype(np.int64)
            changed |= add(a[I]*a[J],"PSD")
        w = Y.sum(1)
        C = weightgram(A,w)
        changed |= add(gramrow(A,C),"gram")
        changed |= add(gramrow(A,optimizedgram(A,Y,C)),"gram")
        if not changed:
            break
    return ("OPEN",it+1,len(rows),round(result.x[-1],8),
            "split suggestion",int(np.argmax(np.diag(Y)-w*w)),
            "marginals/1000",np.rint(w*1000).astype(int).tolist())

for name in names:
    A = nx.to_numpy_array(nx.from_graph6_bytes(name.encode()),nodelist=range(10),dtype=np.int64)
    print(name,close(A),flush=True)
```
