```python
import numpy as np
from collections import Counter
from itertools import product

# Points are the nonzero 4-bit vectors. Compress only by actual GL(4,2)
# equivalences of the selected subset, not by its cardinality.
pts = list(range(1,16))
lines = sorted({tuple(sorted((p,q,p^q))) for p in pts for q in pts if p != q})
planes = [tuple(p for p in pts if (p&t).bit_count()%2 == 0) for t in pts]
L = np.array(lines)-1
P = np.array(planes)-1
I = np.array([[p in l for l in lines] for p in pts], dtype=int)
J = np.array([[set(l)<=set(f) for l in lines] for f in planes], dtype=int)
pencil = np.array([[[i for i,l in enumerate(lines) if p in l and set(l)<=set(f)]
                     for p in f] for f in planes])
assert I.shape==(15,35) and J.shape==(15,35) and pencil.shape==(15,7,3)
gens = [[((p<<1)&15)|(p>>3) for p in pts],
        [p^(2 if p&1 else 0) for p in pts],
        [(p&12)|((p&1)<<1)|((p&2)>>1) for p in pts]]
perm = []
for g in gens:
    table = [0]*32768
    for m in range(1,32768):
        bit = m & -m
        table[m] = table[m^bit] | (1<<(g[bit.bit_length()-1]-1))
    perm.append(table)
seen = set()
reps = []
for m in range(1,32768):
    if m in seen: continue
    orbit = {m}
    stack = [m]
    while stack:
        t = stack.pop()
        for g in perm:
            v = g[t]
            if v not in orbit:
                orbit.add(v)
                stack.append(v)
    seen.update(orbit)
    reps.append(m)
assert len(seen)==32767

def c2(x): return x*(x-1)//2
def c3(x): return x*(x-1)*(x-2)//6
A = np.arange(1,37,dtype=np.int64)[None,:]
N = np.arange(3,37,dtype=np.int64)[:,None]
N2,N3 = c2(N),c3(N)
counts = Counter()
by_slack = Counter()
by_n = Counter()
examples = {}
tight = None
# The four line rules have zero, uniform, or subset-dependent baselines;
# thresholded rules below use all three possible nonzero line thresholds.
rules = [(u,0,1) for u in (0,1,2)] + list(product((0,1,2),(1,2),(1,2,3)))
for mask in reps:
    s = np.array([(mask>>i)&1 for i in range(15)],dtype=np.int64)
    ls,ps = s[L].sum(1),s[P].sum(1)
    for u,v,h in rules:
        c = u+v*(ls>=h)                   # core-line heights
        pc = I@c
        bmin = c[pencil].sum(2).max(1)
        for w,z in product((1,2),(0,1)):
            d = w*s                       # core point + one new element
            bm = np.maximum(c+d[L].max(1), d[L].sum(1))
            em = np.maximum(2*d,d+z)
            for slack in range(5):
                b = bmin + ((ps>=4) if slack in (1,4) else 0)
                f = bm + ((ls>=2) if slack in (2,4) else 0)
                e = em + (s if slack in (3,4) else 0)
                g = 2*z + int(slack==4)
                # For a rank-two flat: B=sum of plane heights above it,
                # k=number of those planes. The three types have j=0,1,2.
                B0 = (b@J)[None,:]+N*f
                B1 = (I@f)[None,:]+(N-1)*e
                B2 = e.sum()+(N-2)*g
                k0,k1,k2 = N+3,N+6,N+13
                Sc2 = (c*c).sum()+N*(d*d).sum()+N2*z*z
                St = c2(c).sum()+N*c2(d).sum()+N2*c2(z)
                V = A**3-3*A*Sc2-((b**3).sum()+N*(f**3).sum()+N2*(e**3).sum()+N3*g**3)
                Q = c3(A-1)-A*St-(c3(b).sum()+N*c3(f).sum()+N2*c3(e).sum()+N3*c3(g))
                for mult,k,B,x in ((1,k0,B0,c),(N,k1,B1,d),(N2,k2,B2,np.array([z]))):
                    V += mult*(3*(B@(x*x))[:,None]-2*(k-1)*(x**3).sum())
                    Q += mult*(((B+1)@c2(x))[:,None]-(k-1)*((x**3-x)//3).sum())
                sign = (V>0)&(Q<0)
                counts["templates"] += 1
                counts["sign pairs"] += int(sign.sum())
                if not sign.any(): continue
                # Necessary flag inequalities only. In particular at a
                # selected p, a>=sum_{lines through p} c_L >= n*w;
                # hence n>36 was not missed for a<=36.
                lo = np.maximum.reduce([
                    (B0-(k0-1)*c).max(1), (B1-(k1-1)*d).max(1),
                    (B2-(k2-1)*z)[:,0], (pc+N*d).max(1),
                    (d.sum()+(N-1)*z)[:,0]])
                ok = sign & (A>=lo[:,None])
                if not ok.any(): continue
                counts["local templates"] += 1
                counts["local pairs"] += int(ok.sum())
                by_slack[slack] += int(ok.sum())
                for ni in np.flatnonzero(ok.any(1)):
                    by_n[int(N[ni,0])] += int(ok[ni].sum())
                # Prefer examples with room above the necessary lower bound.
                ii,jj = np.where(ok)
                score = A[0,jj]-lo[ii]
                ix = int(np.argmax(score))
                i,j = int(ii[ix]),int(jj[ix])
                val = (int(score[ix]),int(V[i,j]))
                rec = (mask,u,v,h,w,z,slack,int(A[0,j]),int(N[i,0]),int(V[i,j]),int(Q[i,j]))
                if slack not in examples or val>examples[slack][0]:
                    examples[slack] = (val,rec)
                if tight is None or int(Q[i,j])<tight[0]:
                    tight=(int(Q[i,j]),rec)
print("nonempty subset orbits",len(reps),"counts",dict(counts))
print("local sign-passing pairs by slack",dict(sorted(by_slack.items())))
print("local sign-passing pairs by n",dict(sorted(by_n.items())))
print("examples (mask,u,v,h,w,z,slack,a,n,V,-chi)",[x[1] for x in examples.values()])
print("most negative among stored-per-template examples",tight)
```
