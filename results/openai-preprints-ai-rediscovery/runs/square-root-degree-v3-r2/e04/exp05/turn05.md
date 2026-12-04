```python
import itertools as I, math, numpy as np
from collections import defaultdict, Counter

# Recheck AND without consuming any cached list of roots. Enlarge to ALL
# three-input partner truth tables (so also all partners on <=2 inputs).
# Cover the whole parameter interval by exact Bernstein sign/range tests.
m = 3
N = 5*m
T = 2**24
z = np.zeros(N+1,dtype=np.int64)
one = z.copy(); one[0] = 1
p = z.copy(); p[1] = 1
def mul(x,y):
    v = np.convolve(x,y)
    assert not v[N+1:].any()
    return v[:N+1]
def prod(xs):
    a = one
    for x in xs: a = mul(a,x)
    return a
def bernbasis(n,k):
    return prod([p]*k + [one-p]*(n-k))
H = math.lcm(*(math.comb(N,i) for i in range(N+1)))
M = np.array([[math.comb(k,i)*(H//math.comb(N,i)) if k>=i else 0
               for k in range(N+1)] for i in range(N+1)],dtype=np.int64)
def upper(x):
    assert int(np.abs(x).max())*int(M.sum(axis=0).max()) < 2**63
    y = x @ M
    assert int(np.abs(y).max())*T+H < 2**63
    return (y*T+H-1)//H

tables = defaultdict(list)
signs = np.array(list(I.product([-1,1],repeat=m)),dtype=np.int64)
for tab in range(2,2**(2**m),2): # Complement representative: h(0,...,0)=0
    f = [(tab>>i)&1 for i in range(2**m)]
    coeff = f.copy()
    for j in range(m):
        for i in range(2**m):
            if i&(1<<j): coeff[i] -= coeff[i^(1<<j)]
    d = max(i.bit_count() for i,c in enumerate(coeff) if c)
    q = sum(f[i]*bernbasis(m,i.bit_count()) for i in range(2**m))
    grad = np.stack([sum((f[i|(1<<j)]-f[i])*bernbasis(m-1,i.bit_count())
                         for i in range(2**m) if not i&(1<<j)) for j in range(m)])
    tables[d,tuple(q)].append(upper(signs @ grad).max(axis=0))

trip = list(I.combinations_with_replacement(range(4),3))
ids = np.array([a for a in I.product(range(20),repeat=3)
                if a==min(a,a[1:]+a[:1],a[2:]+a[:2])])
K = len(ids)
labels = np.array([[j]+[v for i in a for v in trip[i]] for j in range(4) for a in ids])
ts = (labels[:,1:].reshape(-1,3,3)<2).sum(axis=2)
r = (np.maximum(ts,(labels[:,0]<2)[:,None]+np.minimum(ts,2))+
     np.minimum(np.roll(ts,-1,axis=1),2)).max(axis=1)
assert len(labels)==10720

def quintic(q):
    X = [p,one-p,q,one-q]
    xx = [[X[i] for i in t] for t in trip]
    u = [prod(x) for x in xx]
    v = [prod([one-y for y in x]) for x in xx]
    w = [one-a-b for a,b in zip(u,v)]
    du = [[mul(x[(k+1)%3],x[(k+2)%3]) for k in range(3)] for x in xx]
    diff = [[mul(one-x[(k+1)%3],one-x[(k+2)%3])-a
             for k,a in enumerate(aa)] for x,aa in zip(xx,du)]
    def pairs(fn): return np.array([[fn(i,j) for j in range(20)] for i in range(20)])
    cen = pairs(lambda i,j:mul(u[i]+v[i],w[j]))
    A = []
    for c in X:
        h = [a-mul(c,a+b) for a,b in zip(u,v)]
        g = pairs(lambda i,j:mul(h[i],w[j]))
        lin = [[a+mul(c,b) for a,b in zip(aa,bb)] for aa,bb in zip(du,diff)]
        fw = pairs(lambda i,j:[mul(e,w[j]) for e in lin[i]])
        bw = pairs(lambda i,j:[mul(h[i],e) for e in diff[j]])
        edges = [(ids[:,i],ids[:,(i+1)%3]) for i in range(3)]
        eq = c-p+sum(g[e] for e in edges)
        dc = one-sum(cen[e] for e in edges)
        D = np.concatenate([eq[:,None],dc[:,None]]+
                           [fw[e]+bw[edges[i-1]] for i,e in enumerate(edges)],axis=1)
        A.append(np.concatenate([upper(D),upper(-D)],axis=1))
    return np.concatenate(A)

# Columns of S give left-half Bernstein coefficients, with divisors 2^k.
S = np.array([[math.comb(k,i) if i<=k else 0 for k in range(N+1)]
              for i in range(N+1)],dtype=np.int64)
den = 2**np.arange(N+1,dtype=np.int64)
def left(A):
    return ((A @ S)+(den-1))//den
def nozero(B,l,h,depth):
    return ((B.max(axis=1)<=0)&(B.min(axis=1)<0)&
            ((l==0)|(B[:,0]<0))&((h==2**depth)|(B[:,-1]<0)))

stats = Counter()
miss = []
def search(ix,A,low,l,depth,key):
    h = l+1
    no = nozero(A[:,0],l,h,depth)|nozero(A[:,11],l,h,depth)
    U = A.max(axis=2)
    Uabs = np.maximum(U[:,1:11],U[:,12:22])
    a = np.where(labels[ix]<2,Uabs,0).sum(axis=1)
    b = Uabs.sum(axis=1)-a
    L = U[:,22]
    k = low[ix]
    assert max(map(int,[a.max(),b.max(),L.max(),k.max()])) < 16*T
    win_excluded = k*k > k*a+L*b
    stats['sign-pruned boxes'] += int(no.sum())
    stats['spectrally certified boxes'] += int((~no & win_excluded).sum())
    keep = ~(no|win_excluded)
    if not keep.any(): return
    ix,A = ix[keep],A[keep]
    if depth>=18:
        stats['unresolved boxes'] += len(ix)
        if len(miss)<20:
            miss.append((key,l,depth,len(ix),labels[ix[0]].tolist()))
        return
    search(ix,left(A),low,2*l,depth+1,key)
    search(ix,left(A[:,:,::-1])[:,:,::-1],low,2*l+1,depth+1,key)

print("partner (degree,bias polynomial) classes:",len(tables),flush=True)
for idx,((d,qt),caps) in enumerate(tables.items()):
    q = np.array(qt)
    low = np.array([int(T*math.sqrt((i+math.sqrt(i*i+4*d*(5-i)))/2))-1
                    for i in range(6)],dtype=np.int64)
    assert all(0<k and k**4<=i*T*T*k*k+d*(5-i)*T**4
               for i,k in enumerate(map(int,low)))
    A = quintic(q)
    # max of Bernstein upper coefficients majorizes every signed
    # derivative sum of every partner in this class, simultaneously.
    L = np.max(caps,axis=0)
    A = np.concatenate([A,np.broadcast_to(L,(len(A),1,N+1))],axis=1)
    search(np.arange(len(A)),A,low[r],0,0,(d,qt[:4]))
    stats['profile classes'] += len(A)
    if (idx+1)%10==0: print(idx+1,dict(stats),flush=True)
print("final:",dict(stats),"unresolved examples:",miss)
```
