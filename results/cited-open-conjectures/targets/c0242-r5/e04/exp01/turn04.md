```python
from math import comb
from time import monotonic
import numpy as np
from sympy import primerange

n = 8199
strips = sorted((n-int(p), int(p)) for p in primerange(4100, n+1))
start = monotonic()

def columns(t, e, p):
    assert n == e+p and e < p
    C = []
    for k in range(t, e+1):
        v = (-1)**k * comb(e, k) % p
        C.append((v, v*(e-2*k)**2 % p))
    return np.array(C, np.int32).reshape(-1, 2)

def sums(C, p):
    x = np.zeros(1, np.int32)
    y = x.copy()
    for b,c in C:
        x = np.concatenate((x-b, x, x+b))
        y = np.concatenate((y-c, y, y+c))
    return x%p, y%p

def digits(ids, d):
    ids = np.asarray(ids)
    A = np.empty((len(ids), d), np.int8)
    for j in range(d):
        A[:,j] = ids%3-1
        ids = ids//3
    return A

def pairs(ix, lo, mult, order):
    total = int(mult.sum())
    r = np.repeat(lo-(np.cumsum(mult)-mult), mult) + np.arange(total)
    return np.repeat(ix, mult), order[r]

class Index:
    def __init__(self, C, p, dense=False):
        x,y = sums(C,p)
        key = x+p*y
        del x,y
        self.order = np.argsort(key,kind="stable").astype(np.int32)
        self.dense = dense
        if dense:
            self.pos = np.zeros(p*p+1, np.int32)
            np.add.at(self.pos, key+1, 1)
            np.cumsum(self.pos, dtype=np.int32, out=self.pos)
        else:
            self.key = key[self.order]
            self.mask = (1 << min(22,max(8,(4*len(key)).bit_length())))-1
            self.present = np.zeros(self.mask+1,bool)
            self.present[key&self.mask] = True

    def lookup(self, need):
        if self.dense:
            lo = self.pos[need]
            mult = self.pos[need+1]-lo
            ix = np.flatnonzero(mult)
            return pairs(ix,lo[ix],mult[ix],self.order)
        ix = np.flatnonzero(self.present[need&self.mask])
        q = need[ix]
        lo = np.searchsorted(self.key,q,"left")
        mult = np.searchsorted(self.key,q,"right")-lo
        return pairs(ix,lo,mult,self.order)

def extend(P, C, p):
    w = P.shape[1]
    d = len(C)-w
    _,h = min((len(P)*3**i+3**(d-i),i) for i in range(d+1)
              if 3**(d-i)<=4800000 and 3**i<=4800000)
    idx = Index(C[w+h:],p)
    x,y = sums(C[w:w+h],p)
    out = []
    for a in range(0,len(P),120000):
        U = P[a:a+120000]
        s = U @ C[:w]
        stride = max(1,120000//len(U))
        for j in range(0,len(x),stride):
            u = (-x[j:j+stride,None]-s[:,0])%p
            v = (-y[j:j+stride,None]-s[:,1])%p
            i,r = idx.lookup((u+p*v).ravel())
            if len(r):
                out.append(np.column_stack((U[i%len(U)],digits(j+i//len(U),h),
                                            digits(r,d-h))))
    return np.vstack(out) if out else np.empty((0,len(C)),np.int8)

def follow(t, b, P, es):
    for e,p in es:
        P = extend(P,columns(t,e,p),p)
        counts = np.bincount(np.argmax(P[:,:b]!=0,axis=1),minlength=b)
        print("t range", (t,t+b-1), "endpoint", e, "prime", p,
              "counts", counts.tolist(), flush=True)
        if not len(P):
            return True
        if e>=t+130:
            return False
    return False

done789 = follow(789,1,np.ones((1,1),np.int8),[(e,p) for e,p in strips if e>=789])

# At the longest initial gap, stream every match of the first strip into
# the second. Keep an actual assignment only after BOTH primes match.
t,b = 2577,5
es = [(e,p) for e,p in strips if e>=t]
(e,p),(f,q) = es[:2]
C,H = columns(t,e,p),columns(t,f,q)
w = len(C)
u,v = w-14-11,w-14
assert b<=u and f-e<=14
A = digits(np.arange(3**u),u)
lab = np.argmax(A[:,:b]!=0,axis=1)
A = A[A[np.arange(len(A)),lab]==1]
lab = np.argmax(A[:,:b]!=0,axis=1)
s1,s2 = A@C[:u], A@H[:u]
x1,y1 = sums(C[u:v],p)
x2,y2 = sums(H[u:v],q)
rx,ry = sums(H[v:w],q)
tab1 = Index(C[v:w],p,dense=True)
tab2 = Index(H[w:],q)
cnt1,cnt2 = np.zeros(b,np.int64),np.zeros(b,np.int64)
out = []
for a,label in enumerate(lab):
    need = ((-s1[a,0]-x1)%p) + p*((-s1[a,1]-y1)%p)
    i,r = tab1.lookup(need)
    cnt1[label] += len(i)
    need2 = ((-s2[a,0]-x2[i]-rx[r])%q) + q*((-s2[a,1]-y2[i]-ry[r])%q)
    j,h = tab2.lookup(need2)
    cnt2[label] += len(j)
    if len(j):
        out.append(np.column_stack((np.broadcast_to(A[a],(len(j),u)),
                                    digits(i[j],v-u),digits(r[j],w-v),digits(h,f-e))))
print("t range",(t,t+b-1),"endpoint",e,"prime",p,"counts",cnt1.tolist(),flush=True)
print("t range",(t,t+b-1),"endpoint",f,"prime",q,"counts",cnt2.tolist(),flush=True)
del tab1,tab2,rx,ry
P = np.vstack(out) if out else np.empty((0,len(H)),np.int8)
assert not ((P[:,:w]@C)%p).any() and not ((P@H)%q).any()
assert np.array_equal(cnt2,np.bincount(np.argmax(P[:,:b]!=0,axis=1),minlength=b))
done2577 = not len(P) or follow(t,b,P,es[2:])
print("exhausted [789], [2577..2581]:",done789,done2577)
print("elapsed:",round(monotonic()-start,2))
```
