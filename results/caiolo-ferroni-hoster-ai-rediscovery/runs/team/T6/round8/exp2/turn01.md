```python
from itertools import combinations, product
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

def qbin(n, k, q):
    a = b = 1
    for i in range(k):
        a *= q**(n-i)-1
        b *= q**(i+1)-1
    return a//b

class Grass:
    def __init__(self, q):
        self.q = q
        self.pw = q**np.arange(6, dtype=np.int32)
        v = np.arange(q**6, dtype=np.int32)
        self.dig = d = (v[:, None]//self.pw) % q
        self.piv = np.argmax(d != 0, axis=1).astype(np.int32)
        inv = np.array([0]+[pow(i,-1,q) for i in range(1,q)], dtype=np.int32)
        self.mul = np.array([((i*d)%q) @ self.pw for i in range(q)])
        self.norm = self.mul[inv[d[v,self.piv]], v]
        self.h = h = q**3
        t = d[:h,:3]
        self.lo = ((t[:,None,:]-t[None,:,:]) % q) @ self.pw[:3]
        self.hi = h*self.lo
        self.cells = [[] for _ in range(7)]
        self.off = np.zeros(64, dtype=np.int32)
        self.contrib = np.zeros((64,len(v)), dtype=np.int32)
        self.total = []
        for k in range(7):
            offset = 0
            for P in combinations(range(6),k):
                mask = sum(1<<p for p in P)
                self.off[mask] = offset
                stride = 1
                rows = []
                for p in P:
                    cols = [j for j in range(p+1,6) if j not in P]
                    size = q**len(cols)
                    pat = np.full(size,self.pw[p],dtype=np.int32)
                    w = np.zeros(6,dtype=np.int32)
                    for j,col in enumerate(cols):
                        pat += self.pw[col]*((np.arange(size,dtype=np.int32)//q**j)%q)
                        w[col] = stride*q**j
                    match = self.piv == p
                    self.contrib[mask,match] = d[match] @ w
                    rows.append((stride,size,pat))
                    stride *= size
                self.cells[k].append((offset,stride,rows))
                offset += stride
            assert offset == qbin(6,k,q)
            self.total.append(offset)

        I,J = np.triu_indices(3)
        mats = np.zeros((len(v),3,3),dtype=np.int32)
        mats[:,I,J] = mats[:,J,I] = d
        self.gens = []
        eye = np.eye(3,dtype=np.int32)
        shear = eye.copy()
        shear[0,1] = 1
        for g in (eye[[1,2,0]], shear, np.diag([2,1,1]).astype(np.int32)):
            self.gens.append((((g @ mats @ g.T)[:,I,J] % q) @ self.pw))
        a,b,c,e,f,g = d.T
        det = (a*(e*g-f*f)-b*(b*g-c*f)+c*(b*f-c*e)) % q
        self.types = np.ones(len(v),dtype=np.int32)
        for minor in (a*e-b*b, a*g-c*c, e*g-f*f):
            nz = minor % q != 0
            self.types[nz] = np.where(np.isin((-minor[nz])%q,
                                               [i*i%q for i in range(1,q)]),2,4)
        self.types[det != 0] = 8

    def sub(self,v,w):
        h = self.h
        return self.lo[v%h,w%h]+self.hi[v//h,w//h]

    def ids(self,A):
        k,n = A.shape
        mask = np.zeros(n,dtype=np.int32)
        for i in range(k):
            u = self.norm[A[i]]
            p = self.piv[u]
            mask |= 1<<p
            A[i] = u
            for j in range(k):
                if j != i:
                    v = A[j]
                    A[j] = self.sub(v,self.mul[self.dig[v,p],u])
        ix = self.off[mask].copy()
        for row in A:
            ix += self.contrib[mask,row]
        return ix

    def build(self,rows,n):
        return np.array([pat[(n//s)%z] for s,z,pat in rows],dtype=np.int32).reshape(len(rows),len(n))

    def basis(self,k,ix):
        for start,size,rows in self.cells[k]:
            if start <= ix < start+size:
                return self.build(rows,np.array([ix-start],dtype=np.int32))[:,0]
        raise ValueError(ix)

    def partition(self,k):
        n = self.total[k]
        if n == 1:
            return np.zeros(1,dtype=np.int32),[self.basis(k,0)],[1]
        edges = np.empty((n,len(self.gens)),dtype=np.int32)
        for start,size,rows in self.cells[k]:
            for j in range(0,size,32768):
                indices = np.arange(j,min(size,j+32768),dtype=np.int32)
                A = self.build(rows,indices)
                for gi,g in enumerate(self.gens):
                    edges[start+j:start+j+len(indices),gi] = self.ids(g[A])
        step = len(self.gens)
        graph = csr_matrix((np.ones(edges.size,dtype=np.bool_),edges.ravel(),
                            np.arange(0,edges.size+1,step,dtype=np.int32)),shape=(n,n))
        _,labels = connected_components(graph,directed=False)
        del graph,edges
        ids,first,counts = np.unique(labels,return_index=True,return_counts=True)
        assert np.array_equal(ids,np.arange(len(ids)))
        return labels,[self.basis(k,int(i)) for i in first],counts.tolist()

    def hyper_ids(self,B):
        k,q = len(B),self.q
        out = []
        for j in range(k):
            n = q**j
            A = np.repeat(np.delete(B,j)[:,None],n,axis=1)
            t = np.arange(n,dtype=np.int32)
            for i in range(j):
                A[i] = self.sub(A[i],self.mul[(t//q**i)%q,B[j]])
            out.append(self.ids(A))
        return np.concatenate(out)

    def data(self):
        labels = reps = None
        adj, sizes, bits = {},[],None
        for k in range(7):
            newlabels,newreps,counts = self.partition(k)
            if k:
                adj[k] = np.array([np.bincount(labels[self.hyper_ids(B)],minlength=len(reps))
                                   for B in newreps],dtype=np.int64)
            if k == 1:
                bits = [int(self.types[B[0]]) for B in newreps]
                assert sorted(bits) == [1,2,4,8]
            labels,reps = newlabels,newreps
            sizes.append(counts)
        return adj,bits,sizes

def orth_data(q,delta):
    nonsq = next(i for i in range(1,q) if pow(i,(q-1)//2,q)==q-1)
    def cls(z):
        return int(pow(z%q,(q-1)//2,q)==q-1)
    def hyper(k,s,e):
        h = Counter()
        if k>s:
            h[s,e] += (q**k-q**s)//(q-1)
        diag = [1]*(s-1)+([nonsq if e else 1] if s else [])
        for j in range(s):
            for tail in product(range(q),repeat=s-1-j):
                z = (diag[j]+sum(co*x*x for co,x in zip(diag[j+1:],tail)))%q
                if z:
                    h[s-1,e^cls(z)] += 1
                else:
                    h[s-2,e^cls(-1)] += 1
        assert sum(h.values()) == qbin(k,1,q)
        return h
    types = [(6,delta)]
    adj = {}
    for k in range(6,0,-1):
        maps = [hyper(k,s,e) for s,e in types]
        types = sorted(set().union(*maps))
        adj[k] = np.array([[h[t] for t in types] for h in maps],dtype=np.int64)
        if k == 2:
            bits = [1 if not s else 2<<e for s,e in types]
    return adj,bits

def scan(q,adj,bits,masks,sizes=None,planes=False):
    N = {}
    for j in range(1,7):
        N[j,j-1] = adj[j]
        for i in range(j-2,-1,-1):
            flags = N[j,i+1] @ adj[i+1]
            mult = (q**(j-i)-1)//(q-1)
            assert not (flags%mult).any()
            N[j,i] = flags//mult
        for i in range(j):
            assert (N[j,i].sum(axis=1)==qbin(j,i,q)).all()
    if sizes is not None:
        for i in range(6):
            assert list(N[6,i][0]) == sizes[i]
    if planes:
        sig = N[3,1] @ np.array([[int(b==t) for t in (1,2,4,8)] for b in bits])
        expected = [(1,q*q+q,0,0),(q+1,q*(q+1)//2,q*(q-1)//2,0)]
        assert all(any(tuple(row)==s for row in sig) for s in expected)
        print("plane signatures verified:",expected,flush=True)
    records = []
    for mask in masks:
        kept = np.array([bool(b&mask) for b in bits],dtype=np.int64)
        points = [np.zeros(1,dtype=np.int64),kept]+[N[j,1]@kept for j in range(2,7)]
        flat = [np.ones(1,dtype=bool)]
        for j in range(1,7):
            # A proper retained span is contained in an ambient hyperplane.
            flat.append(~((adj[j]>0)&(points[j][:,None]==points[j-1])).any(axis=1))
        assert flat[6].all(), ("not rank six",mask)
        f = []
        for S in range(32):
            v = np.ones(1,dtype=np.int64)
            last = 6
            for j in range(5,0,-1):
                if S & (1<<(j-1)):
                    v = (v @ N[last,j])*flat[j]
                    last = j
            f.append(int(v.sum()))
        h = f.copy()
        for i in range(5):
            for S in range(32):
                if (S>>i)&1:
                    h[S] -= h[S^(1<<i)]
        assert min(h)>=0
        a,b,c = (sum(h[31^S] for S in range(16)
                     if not (S&(S<<1)) and S.bit_count()==k) for k in range(3))
        assert min(a,b,c)>0
        records.append((Fraction(4*a*c,b*b),mask,int(points[6][0]),(a,b,c),b*b-4*a*c))
    return records

for q in (3,5):
    print("q =",q,flush=True)
    controls = []
    for delta in (0,1):
        z = scan(q,*orth_data(q,delta),range(1,7))
        mx = max(r[0] for r in z)
        print("one-form determinant class",delta,"best",
              [r for r in z if r[0]==mx],flush=True)
        controls.extend(z)
    print("one-form overall",max(r[0] for r in controls),flush=True)
    adj,bits,sizes = Grass(q).data()
    print("congruence orbit counts",list(map(len,sizes)),"ambient totals",list(map(sum,sizes)),flush=True)
    results = scan(q,adj,bits,range(1,16),sizes,True)
    for r in results:
        print("mask",r[1],"points",r[2],"gamma",r[3],"ratio",r[0],"delta",r[4])
    mx = max(r[0] for r in results)
    print("maximum",mx,float(mx),"masks",[r[1] for r in results if r[0]==mx],
          "min delta",min(r[4] for r in results),flush=True)
    assert results[-1][3][0] == q**15
```
