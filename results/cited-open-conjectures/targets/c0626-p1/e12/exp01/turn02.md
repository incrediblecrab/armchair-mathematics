```python
from itertools import product, combinations
from collections import Counter
from functools import lru_cache
from math import comb, factorial
import numpy as np
from scipy.optimize import linprog

C = comb(18,9)
lam = (7,0,0)
types = Counter(tuple(sorted((h.count(i) for i in range(3)),reverse=True))
                for h in product(range(3),repeat=7)
                if next((x for x in h if x),0)==1)
ks = sorted(set(types)-{lam})
excluded = {(1,15,0),(10,6,0),(12,2,2),(11,4,1)}
profiles = [(c,a,b) for c in range(16) for a in range(17-c)
            for b in [16-c-a] if a>=b and (a-b)%3==0 and (c,a,b) not in excluded]
print("Profiles from stated sum/outside conditions, less four exclusions:",
      len(profiles), profiles, flush=True)
# Keep the entire superset rather than guessing which two additional
# profiles the earlier search omitted.
@lru_cache(None)
def scalar(w):
    a,b,c = w
    t = 2*(b+2*c)%3
    return sum(comb(a,9-i-j)*comb(b,i)*comb(c,j)
               for i in range(min(b,9)+1) for j in range(min(c,9-i)+1)
               if 0<=9-i-j<=a and (i+2*j)%3==t)
def weight(d):
    odd=[i for i in range(3) if d[i]%2]
    if len(odd)!=1: return 0,-1
    u=odd[0]
    m=d[u]
    for i,n in enumerate(d):
        v=n-(i==u)
        m*=factorial(v)//(2**(v//2)*factorial(v//2))
    return m,u
def cost(d,w):
    m,u=weight(d)
    return m*scalar(tuple(w[i]+2*(i==u) for i in range(3))) if m else 0
def mom(d,w):
    return (sum(comb(n,2) for n in w),sum(comb(n,3) for n in w),
            sum(a*b for a,b in zip(d,w)),sum(comb(a,2)*b for a,b in zip(d,w)),
            sum(a*comb(b,2) for a,b in zip(d,w)))
tot=(364*comb(16,2),121*comb(16,3),364*7*16,121*comb(7,2)*16,121*7*comb(16,2))
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
assert sum(types.values())==1093 and sum(types[d]*weight(d)[0] for d in types)==4200
scale=10**6
threshold=105*13*C
cert={p:[] for p in profiles}
for L in range(8,17):
    groups=[]
    E=[]
    costs=[]
    for i,d in enumerate(ks):
        g=[]
        for x in range(L+1):
            for y in range(L+1):
                w=(x,y,16-x-y)
                if not 0<=w[2]<=L or (w[1]+2*w[2]-d[1]-2*d[2])%3: continue
                m=mom(d,w)
                v=cost(d,w)
                g.append((m,v))
                E.append([int(i==j) for j in range(len(ks))]+list(m))
                costs.append(v)
        groups.append(g)
    A=np.array(E,dtype=float).T
    for p in profiles:
        rhs=tuple(x-y for x,y in zip(tot,mom(lam,p)))
        B=[types[d] for d in ks]+list(rhs)
        res=linprog(costs,A_eq=A,b_eq=B,bounds=(0,None),method="highs")
        if not res.success: continue
        v=tuple(round(scale*x) for x in res.eqlin.marginals[-5:])
        num=scale*cost(lam,p)+dot(v,rhs)
        for d,g in zip(ks,groups):
            num+=types[d]*min(scale*q-dot(v,m) for m,q in g)
        if num>scale*threshold:
            cert[p].append((L,(num-scale*threshold+27*scale-1)//(27*scale)))
print("Certified (largest excluded nonconstant coset cap, lower bound on sum of counts):")
for p in profiles: print(p,max(cert[p],default=None))

# Also exercise all 105 tests on actual integral admissible W in each profile.
# Here the double hyperplane is sum(x_i)=1; the other layers are 2 and 0.
pts=np.array(list(product(range(3),repeat=7)),dtype=np.int16)
powers=3**np.arange(6,-1,-1,dtype=np.int64)
D=np.eye(7,dtype=np.int16)
did=list(map(int,D@powers))
layer=(pts.sum(axis=1)-1)%3
def match(ids):
    if not ids:
        yield ()
    else:
        a=ids[0]
        for j in range(1,len(ids)):
            for ps in match(ids[1:j]+ids[j+1:]):
                yield ((a,ids[j]),)+ps
directions=np.array([h for h in product(range(3),repeat=4)
                     if next((x for x in h if x),0)==1],dtype=np.int16)
matchings=[(u,ps) for u in range(7) for ps in match([i for i in range(7) if i!=u])]
assert len(matchings)==105 and len(directions)==40
rng=np.random.default_rng(413797)
def sample(p):
    for attempt in range(1000):
        pool=set(did)
        banned=set(did)
        for a,b in combinations(did,2):
            banned.add(int(((-pts[a]-pts[b])%3)@powers))
        W=[]
        labels=np.repeat(np.arange(3),p)
        rng.shuffle(labels)
        for lab in labels[:-1]:
            for trial in range(200):
                x=int(rng.choice(fibres[lab]))
                if x not in banned: break
            else: break
            banned.update(map(int,((-pts[list(pool)]-pts[x])%3)@powers))
            banned.add(x); pool.add(x); W.append(x)
        if len(W)!=15: continue
        last=(np.ones(7,dtype=int)-pts[W].sum(axis=0))%3
        x=int(last@powers)
        if x not in banned and layer[x]==labels[-1]: return W+[x]
    raise RuntimeError(("no sample",p))
fibres=[np.flatnonzero(layer==i) for i in range(3)]
table=np.zeros((19,19),dtype=np.int64)
for a in range(19):
    for b in range(19-a):
        table[a,b]=scalar((a,b,18-a-b))
mins=[]
for p in profiles:
    W=sample(p)
    counts=[]
    for u,ps in matchings:
        R=np.vstack((pts[W],D[u],D[u]))
        Q=np.column_stack([R[:,u]]+[(R[:,a]+R[:,b])%3 for a,b in ps])
        H=Q@directions.T%3
        numer=int(table[(H==0).sum(axis=0),(H==1).sum(axis=0)].sum())-13*C
        assert numer>=0 and numer%27==0
        n=numer//27
        if not counts:
            idx=np.array(list(combinations(range(18),9))) if not mins else idx
            target=2*Q.sum(axis=0)%3
            assert np.count_nonzero(((Q[idx].sum(axis=1)%3)==target).all(axis=1))==n
        counts.append(n)
    mins.append(min(counts))
    print("sample",p,"positive tests",sum(n>0 for n in counts),
          "min/max",min(counts),max(counts))
print("Lowest individual count across samples:",min(mins))
```
