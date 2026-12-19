```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb, gcd
from time import monotonic
import numpy as np

start = monotonic()
T = [(1,9),(1,8),(2,8),(2,7),(3,7),(3,6),(4,6)]
def mul(A,B):
    C = Counter()
    for (a,b,c,d,e,f,g),v in A.items():
        for (h,i,j,k,l,m,n),w in B.items():
            C[a+h,b+i,c+j,d+k,e+l,f+m,g+n] += v*w
    return C

@lru_cache(None)
def P(a,b):
    if a>b: return P(b,a)
    if b-a in (1,9): return Counter({(0,)*7:1})
    if (a,b) in T:
        return Counter({tuple(int(x==(a,b)) for x in T):1})
    k,i,j = next((k,i,j) for k,(i,j) in enumerate(T) if a<i<b<j or i<a<j<b)
    Q = mul(P(a,i),P(b,j))+mul(P(a,j),P(b,i))
    return Counter({u[:k]+(u[k]-1,)+u[k+1:]:v for u,v in Q.items()})

def groups(base,direction):
    out = defaultdict(Counter)
    for (x,y,i,j,z,w,r),c in base.items():
        if direction==2: p,s,fixed = j,y-j,w
        elif direction==4: p,s,fixed = y,j-y,w
        else: p,s,fixed = y,w,y-j
        out[x,r,z-i,fixed][i,p,s] += c
    return out

def exact(G,b,H,T0):
    v = Counter()
    for (i,p,s),c in G.items():
        h,t = H+i,T0-p
        if 0<=t<=h<=b: v[s] += c*comb(b,h)*comb(h,t)
    return dict(sorted(v.items()))

base2 = mul(mul(P(0,5),P(0,5)),P(6,9))
G = groups(base2,2)[-1,-1,0,0]
# Same boundary as the b=80 witness: H=p+1, T0=p. Reduce the
# neighboring triple by its gcd to look for an easy-to-check certificate.
best = None
for b in range(3,401):
    for p in range(2,b):
        u,v = p+1,b-p+1
        den = v*(b+1)
        A = u*u*v + (4*u+4*v)*(b+1)
        B = (u+5*v)*(b+1)
        C = den
        if B*B >= A*C: continue
        g = gcd(gcd(A,B),C)
        hit = (A//g,b,p,B//g,C//g)
        if best is None or hit<best: best = hit
A,b,p,B,C = best
v = exact(G,b,p+1,p)
assert sorted(v)==[-2,-1,0,1]
scale = v[1]//C
assert [v[s] for s in (-1,0,1)] == [scale*x for x in (A,B,C)]
print("Compact Ptolemy certificate: b,p",b,p,"alpha",
      (-1,"q",-p-1,p-b,b-p-1,0,-1),"q and coefficient",
      [(s+p,c) for s,c in v.items()],"last triple /",scale,"=",(A,B,C),
      "B^2, A*C =",B*B,A*C,flush=True)
print("Relevant base terms (beta2,beta3,beta4,coefficient):",
      sorted((s+j,i,j,c) for (i,j,s),c in G.items() if 0<=p-j<=p+1+i<=b),
      flush=True)

# Look specifically for failure of unimodality. A fall at one edge followed
# by a rise at a later edge is equivalent to failure, even with plateaus.
# For fixed group, the row is a nonnegative mixture of rows indexed by (i,p).
# Rule out impossible edge pairs by allowing arbitrary nonnegative weights.
def plans(G):
    strips = defaultdict(dict)
    for (i,p,s),c in G.items(): strips[i,p][s] = c
    cols = list(strips)
    lo = min(s for i,p,s in G)
    hi = max(s for i,p,s in G)
    diff = [[strips[k].get(s+1,0)-strips[k].get(s,0) for k in cols]
            for s in range(lo,hi)]
    plans = []
    for t,D in enumerate(diff):
        neg = [i for i,d in enumerate(D) if d<0]
        if not neg: continue
        for z in range(t+1,len(diff)):
            E = diff[z]
            pos = [i for i,e in enumerate(E) if e>0]
            if not pos: continue
            if (any(E[i]>0 for i in neg) or
                any((-D[i])*E[j] > (-E[i])*D[j] for i in neg for j in pos)):
                plans.append((t,z))
    return cols,diff,plans

@lru_cache(None)
def grid(K):
    # All small deficits, plus faces on which the other two multinomial
    # counts grow in given ratios. Every sampled weight is an exact integer.
    small = range(min(7,K+2))
    ns = set(product(small,repeat=3))
    for k in range(min(6,K+1)):
        for t in (8,24,64,256,2048):
            for h,l in [(1,1),(1,2),(2,3),(1,4),(1,12),(1,64),(3,4)]:
                x,y = t*h,t*l
                ns.update(((k,x,y),(k,y,x),(x,k,y),(y,k,x),(x,y,k),(y,x,k)))
    ns = sorted(n for n in ns if sum(n)>K)
    arr = np.array(ns,dtype=object).T
    fall = [[np.ones(len(ns),dtype=object)] for _ in range(3)]
    for axis in range(3):
        for k in range(K):
            fall[axis].append(fall[axis][-1]*(arr[axis]-k))
    return ns,fall

@lru_cache(maxsize=384)
def weight(K,i,j,k):
    _,F = grid(K)
    return F[0][i]*F[1][j]*F[2][k]

def process(base,a):
    counts = [0,0,0,0]
    for direction in (2,4,6):
        for key,G in groups(base,direction).items():
            counts[0] += 1
            cols,D,pairs = plans(G)
            if not pairs: continue
            counts[1] += 1
            ilo = min(i for i,p in cols)
            plo = min(p for i,p in cols)
            top = max(i+p for i,p in cols)
            K = top-ilo-plo
            ns,_ = grid(K)
            counts[2] += len(ns)
            W = [weight(K,p-plo,top-i-p,i-ilo) for i,p in cols]
            signs = {}
            for e in sorted({i for pair in pairs for i in pair}):
                signs[e] = np.sign(sum(d*w for d,w in zip(D[e],W) if d))
            for t,z in pairs:
                ix = np.flatnonzero((signs[t]<0)&(signs[z]>0))
                if not len(ix): continue
                n1,n2,n3 = ns[int(ix[0])]
                b = n1+n2+n3-K
                T0,H = n1+plo,b-n3-ilo
                result = exact(G,b,H,T0)
                offset = {2:T0,4:T0-b,6:0}[direction]
                x,r,delta,fixed = key
                alpha = [x,0,-H,0,b-H+delta,0,r]
                if direction==2: alpha[3],alpha[5] = T0-b,fixed
                elif direction==4: alpha[1],alpha[5] = T0,fixed
                else: alpha[1],alpha[3] = T0,T0-b-fixed
                alpha[direction-1] = "q"
                g = gcd(*result.values())
                vals = [result.get(s,0)//g for s in range(min(result),max(result)+1)]
                print("VALLEY nested a,b",a,b,"alpha",alpha,
                      "q starts",min(result)+offset,"row divided by gcd",vals,
                      "group,H,T0",key,H,T0,flush=True)
                return True
            if monotonic()-start>200:
                print("partial screening a",a,counts[:3],flush=True)
                return None
    print("nested a",a,"invariant groups",counts[0],
          "groups not ruled out for ALL b by mixture test",counts[1],
          "exact group/parameter rows sampled in those groups",counts[2],flush=True)
    return False

base = P(6,9)
for a in range(1,9):
    if monotonic()-start>180: break
    base = mul(base,P(0,5))
    if process(base,a) is not False: break
```
