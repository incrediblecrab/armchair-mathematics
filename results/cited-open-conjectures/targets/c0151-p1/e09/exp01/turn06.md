```python
from fractions import Fraction
from itertools import combinations_with_replacement
from time import monotonic
from math import gcd
import hashlib
import numpy as np
import networkx as nx
from scipy.optimize import linprog

names = r"""I?LT]^u}W I@UmfZr~_ Isiu^AX{? I]l}fbaBw IMl~fQipW IMd~fQiJW IMk|fRFx_ IMl~fQiDw IMl^fRFz? Ikl~FaNl_ IMl~fRFi_ IKk}fRF\_ IKl\fRF\_ IMd~fRFj_ IMl~fRFsO IMl~fRFho IKl~fRFTo IMl~fRDhg IMlne^gVG IMl~E^gUg I]dne]kV?""".split()
I,J = np.triu_indices(10)
E = np.eye(10,dtype=np.int64)
O = np.ones(10,dtype=np.int64)
G = 128
def sym(h,k):
    return h[I]*k[J]+h[J]*k[I]

def solve(name,deadline):
    A = nx.to_numpy_array(nx.from_graph6_bytes(name.encode()),nodelist=range(10),dtype=np.int64)
    H = list(E)
    for a,b in [(0,1),(1,4)]:
        H.extend(9*(b-a)**2*A[i]-4*b*(b-2*a)*O-4*b*b*E[i] for i in range(10))
    fixed = [sym(h,k) for h,k in combinations_with_replacement(H,2)
             if not (np.all(h>=0) and np.all(k>=0))]
    fixed += [9*sym(O-E[i],A[i])-8 for i in range(10)]
    gram,psd,keys = [],[],set()
    def put(row,bank):
        t = row.tobytes()
        if t in keys:
            return False
        keys.add(t)
        bank.append(row)
        return True
    def addgram(Y):
        w = np.maximum(Y.sum(1),1e-8)
        r = np.sqrt(w)
        d,U = np.linalg.eigh((r[:,None]*A)*r)
        Z = U*np.sqrt(np.maximum(0,-d))/r[:,None]
        C = Z@Z.T
        def addC(C):
            d,U = np.linalg.eigh(C)
            Z = np.rint(G*U*np.sqrt(np.maximum(0,d))).astype(np.int64)
            M = G**2*A+Z@Z.T
            assert np.max(abs(M)) < 100000000
            return put(9*M[I,J]**2-4*G**4,gram)
        changed = addC(C)
        V = C.copy()
        L = max(float(Y.max()),1e-8)
        for k in range(80):
            d,U = np.linalg.eigh(V-Y*(V+A)/L)
            T = (U*np.maximum(0,d))@U.T
            V = T+(k/(k+3))*(T-C)
            C = T
        return addC(C) or changed
    addgram(np.ones((10,10))/100)
    stack = [((),())]
    nodes = leaves = maxdepth = 0
    worst = None
    digest = hashlib.sha256()
    while stack and monotonic()<deadline and nodes<900:
        path,facets = stack.pop()
        nodes += 1
        maxdepth = max(maxdepth,len(path))
        extras = [sym(h,k) for h in facets for k in H]
        extras.extend(sym(h,k) for h,k in combinations_with_replacement(facets,2))
        closed = False
        for it in range(4):
            R = np.asarray(fixed+extras+psd+gram)
            ng = len(gram)
            scale = np.maximum(1,np.max(abs(R),axis=1))
            F = R / scale[:,None]
            # z only measures the margin of the Gram rows; the other rows
            # are valid even without a strict crossing.
            zcol = np.zeros(len(R))
            zcol[-ng:] = 1
            res = linprog(np.r_[np.zeros(55),-1.],A_ub=np.column_stack((-F,zcol)),
                          b_ub=np.zeros(len(R)),A_eq=[np.r_[np.ones(55),0]],
                          b_eq=[1],bounds=[(0,None)]*55+[(None,None)],method="highs")
            if not res.success:
                # The non-Gram constraints may themselves be infeasible.
                res = linprog(np.r_[np.zeros(55),-1.],A_ub=np.column_stack((-F,np.ones(len(R)))),
                              b_ub=np.zeros(len(R)),A_eq=[np.r_[np.ones(55),0]],
                              b_eq=[1],bounds=[(0,None)]*55+[(None,None)],method="highs")
            if not res.success:
                return ("LP failure",res.message,nodes)
            if res.x[-1] < 1e-10:
                m = [(i,max(0,round(float(z)*(1<<82)/int(scale[i]))))
                     for i,z in enumerate(-res.ineqlin.marginals) if z>0]
                B = max(sum(z*int(R[i,j]) for i,z in m) for j in range(55))
                g = sum(z for i,z in m if i>=len(R)-ng)
                if B<0 or (B==0 and g):
                    if g:
                        bound = Fraction(4,9)+Fraction(B,9*g*G**4)
                        worst = bound if worst is None else max(bound,worst)
                    digest.update(repr((path,[(R[i].tolist(),z) for i,z in m],B)).encode())
                    leaves += 1
                    closed = True
                    break
            y = res.x[:55]
            Y = np.zeros((10,10))
            Y[I,J] = np.maximum(0,y)/np.where(I==J,1,2)
            Y[J,I] = Y[I,J]
            w = Y.sum(1)
            cov = Y-np.outer(w,w)
            if it==3:
                break
            change = False
            d,U = np.linalg.eigh(Y)
            for v in U[:,d < -1e-7].T:
                a = np.rint(128*v/max(abs(v))).astype(np.int64)
                change |= put(a[I]*a[J],psd)
            change |= addgram(Y)
            if not change:
                break
        if closed:
            continue
        # Bisect a weight or a subset mass, choosing the largest lifted
        # variance. A subset cut can separate mixtures of boundary supports.
        _,U = np.linalg.eigh(cov)
        perm = np.argsort(U[:,-1])
        dirs = list(E)+[E[perm[:k]].sum(0) for k in range(2,9)]
        split = None
        for s in sorted(dirs,key=lambda v:float(v@cov@v),reverse=True):
            mask = sum(int(a)<<i for i,a in enumerate(s))
            if 1023-mask<mask:
                s = O-s
                mask = 1023-mask
            low,high = Fraction(0),Fraction(1)
            for m,t,sgn in path:
                if mask==m:
                    if sgn==1: low = max(low,t)
                    else: high = min(high,t)
            pos = Fraction(float(s@w)).limit_denominator(128)
            if not (low<pos<high):
                pos = (low+high)/2
            if pos.denominator>8192 or not (low<pos<high):
                continue
            h = pos.denominator*s-pos.numerator*O
            split = (mask,pos,h)
            break
        if split is None:
            return ("unsplit",path)
        mask,t,h = split
        for sg in (-1,1):
            stack.append((path+((mask,t,sg),),facets+(sg*h,)))
    return ("CLOSED" if not stack else "OPEN",nodes,leaves,len(stack),maxdepth,
            str(worst),len(gram),digest.hexdigest()[:16])

start = monotonic()
for n,name in enumerate(names):
    budget = min(16.,(274-(monotonic()-start))/(len(names)-n))
    if budget <= 0:
        break
    print(name,solve(name,monotonic()+budget),flush=True)
```
