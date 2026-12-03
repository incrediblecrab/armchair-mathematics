```python
from math import comb
from time import monotonic
from itertools import combinations_with_replacement
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

start = monotonic()
def L(m,r):
    return sum(comb(m,i) for i in range(r+1))
def products(p,q):
    return [2*L(p+2*r,r)*L(q+8-2*r,4-r) for r in range(5)]
def bits(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
def it(mask):
    while mask:
        z = mask & -mask
        yield z.bit_length()-1
        mask ^= z

pref = np.array([[(m & ((1<<j)-1)).bit_count() for m in range(512)]
                 for j in range(10)],dtype=np.int16)
H = np.maximum.reduce([row[:,None]+row-j for j,row in enumerate(pref)])
V = [(a,m,b) for a in range(5) for b in range(5-a) for m in range(512)
     if H[m,m]>=max(2*a,2*(m.bit_count()+b)-9)]
a,m,b = np.array(V,dtype=np.int16).T
k = pref[9,m]+b
C = H[m[:,None],m]>=np.maximum(a[:,None]+a,k[:,None]+k-9)
quart = [V.index((r,(1<<(2*r+e))-1,4-r)) for r in range(5) for e in range(2)]
lo = [i for i in range(len(V)) if i not in quart]
pairs = [(2,q) for q in range(2,10)]+[(3,q) for q in range(3,12)]+[
    (4,q) for q in range(4,9)]+[(5,q) for q in range(5,9)]+[(6,9)]
pairs.sort(key=lambda t:(min(abs(t[1]-4*t[0]),abs(2*t[1]-3*t[0])),t))
def audit(p,q,ids):
    tr = [V[i] for i in ids]
    for (a,m,b),(A,M,B) in combinations_with_replacement(tr,2):
        P = max((m&((1<<j)-1)).bit_count()+(M&((1<<j)-1)).bit_count()-j
                for j in range(10))
        assert P>=max(a+A,m.bit_count()+M.bit_count()+b+B-9)
        assert max(0,p-a-A)+(m&M).bit_count()+max(0,b+B-q)>=p
        assert max(0,a+A-p)+9-(m|M).bit_count()+max(0,q-b-B)>=q
    w = sum(comb(p,a)*comb(q,b) for a,m,b in tr)
    assert w>max(products(p,q))
    print("STRICT WIN n,p,q,count,all products,trace triples:",p+q+9,p,q,w,products(p,q),tr,flush=True)

class Relaxation:
    def __init__(self,vertices):
        cc = C[np.ix_(vertices,vertices)]
        groups = defaultdict(list)
        for v,row in zip(vertices,cc):
            groups[bits(row)].append(v)
        reps = [g[0] for g in groups.values()]
        mat = C[np.ix_(reps,reps)]
        perm = sorted(range(len(reps)),key=lambda i:(int(mat[i].sum()),reps[i]))
        self.groups = [groups[bits(cc[vertices.index(reps[i])])] for i in perm]
        self.mat = mat[np.ix_(perm,perm)]
        N = [bits(r) for r in self.mat]
        n = len(N)
        full = (1<<n)-1
        self.conf = [full^s for s in N]
        dom = [sum(1<<j for j in range(n) if (s & ~N[j])==0) for s in N]
        self.order = []
        for i in range(n):
            more = dom[i]^(1<<i)
            while more:
                z = more & -more
                j = z.bit_length()-1
                self.order.append((i,j))
                more &= ~dom[j]
        self.cuts = set()
        for i,f in enumerate(self.conf):
            for j in it(f & ~((1<<(i+1))-1)):
                if not (dom[j] & f)^(1<<j) and not (dom[i] & self.conf[j])^(1<<i):
                    self.cuts.add((i,j))
        self.A = None
        self.verified_pairs = 0
        # The removed edge rows must follow from a retained row by dominance.
        # Verify this for the whole graph, independent of weights.
        tight = [0]*n
        for i,j in self.cuts:
            tight[i] |= 1<<j
            tight[j] |= 1<<i
        sub = [sum(1<<j for j in range(n) if (dom[j]>>i)&1) for i in range(n)]
        covered = []
        for i in reversed(range(n)):
            cov = 0
            for j in it(tight[i]):
                cov |= sub[j]
            for j in it(dom[i]^(1<<i)):
                cov |= covered[n-1-j]
            assert cov == self.conf[i]
            covered.append(cov)
        print("LP graph: classes, dominance covers, maximal forbidden pairs:",
              n,len(self.order),len(self.cuts),flush=True)

    def matrix(self):
        if self.A is None:
            rows,cols,data = [],[],[]
            for r,(i,j) in enumerate(self.order):
                rows.extend((r,r)); cols.extend((i,j)); data.extend((1,-1))
            for r,cl in enumerate(sorted(self.cuts),len(self.order)):
                rows.extend([r]*len(cl)); cols.extend(cl); data.extend([1]*len(cl))
            self.A = coo_matrix((np.array(data,dtype=np.int64),(rows,cols)),
                                shape=(len(self.order)+len(self.cuts),len(self.groups))).tocsr()
            self.rhs = np.ones(self.A.shape[0],dtype=np.int64)
            self.rhs[:len(self.order)]=0
        return self.A,self.rhs

    def separate(self,x,w):
        n = len(x)
        new = set()
        for mode in range(3):
            deg = self.mat.sum(axis=1)
            priority = np.rint(x*1e7).astype(np.int64)
            order = sorted(range(n),key=lambda j:(-priority[j],(deg[j],-w[j],-deg[j])[mode],j))
            allowed = [bits(~r) for r in self.mat[np.ix_(order,order)]]
            positive = sum(1<<h for h,j in enumerate(order) if x[j]>1e-8)
            for h in it(positive):
                av = allowed[h] & positive
                cl = [order[h]]
                while av:
                    z = av & -av
                    u = z.bit_length()-1
                    cl.append(order[u])
                    av &= allowed[u]
                if len(cl)>2 and sum(x[j] for j in cl)>1.000001:
                    c = tuple(sorted(cl))
                    if c not in self.cuts:
                        new.add(c)
        if new:
            for c in new:
                used = 0
                for j in c:
                    assert not (used & ~self.conf[j])
                    used |= 1<<j
            self.cuts.update(new)
            self.A = None
        return len(new)

    def solve(self,p,q,forced,maxrounds,until):
        w = np.array([sum(comb(p,V[i][0])*comb(q,V[i][2]) for i in group)
                      for group in self.groups],dtype=np.int64)
        extra = 0 if forced is None else comb(p,V[forced][0])*comb(q,V[forced][2])
        target = max(products(p,q))
        best = extra+int(w.sum())
        for step in range(maxrounds):
            if monotonic()>=until:
                return "unfinished",best,step
            A,rhs = self.matrix()
            res = linprog(-w,A_ub=A,b_ub=rhs,bounds=(0,1),method="highs-ds",
                          options={"time_limit":max(.1,min(15.,until-monotonic()))})
            if not res.success:
                return "LP limit",best,step
            # The LP is only an oracle. Any nonnegative integer multiplier y
            # yields this rigorous upper bound, regardless of solver tolerance.
            D = 1<<20
            y = np.maximum(0,np.rint(-res.ineqlin.marginals*D)).astype(np.int64)
            assert max(y,default=0)*len(y)*len(w) < 2**62
            upper = extra+(int(rhs@y)+int(np.maximum(0,D*w-A.T@y).sum()))//D
            best = min(best,upper)
            if best<=target:
                return "certified",best,step+1
            sel = [j for j,z in enumerate(res.x) if z>.999999 and w[j]]
            if extra+sum(w[j] for j in sel)>target and self.mat[np.ix_(sel,sel)].all():
                audit(p,q,[i for j in sel for i in self.groups[j]
                           if V[i][0]<=p and V[i][2]<=q]+([] if forced is None else [forced]))
                return "WIN",best,step+1
            if not self.separate(res.x,w):
                return "needs branching",best,step+1
        return "round limit",best,maxrounds

R = Relaxation(lo)
end = start+250
pending = []
for p,q in pairs:
    status,upper,rounds = R.solve(p,q,None,12,min(end,monotonic()+22))
    if status!="certified":
        pending.append((p,q,upper-max(products(p,q))))
    print("zero branch p,q,B,certified upper,rounds,status:",p,q,max(products(p,q)),upper,rounds,status,flush=True)
    if monotonic()>end or status=="WIN":
        break
print("zero branch pending (p,q,upper minus B):",pending,"time:",round(monotonic()-start,1),flush=True)
```
