```python
from itertools import permutations
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
from math import lcm, comb

# A width-two prefix, with arbitrary merging layers, followed by three
# fresh bits. The two terminal states have arbitrary three-bit readouts.
# For nonconstant prefix sign g, ALL relevant prefix bits occur together
# in one supported mask: each unary state update has the form
# g' = alpha(x) g + beta(x). A nonconstant alpha extends the previous
# full monomial; alpha=0 resets; constant nonzero alpha ignores this bit.
#
# Relax the prefix to any bias u and any singleton vector satisfying
# Bessel with budget 1-u^2. Test the resulting CONTINUUM of weighted
# inequalities, not just individual weights. At each bias the cost
# family on (prefix block,three suffix bits) is independent of u:
# if D_T != 0 use block+T, else if B_T != 0 use T, where f=B+gD.

N=8
W=[[1-2*((s&x).bit_count()%2) for x in range(N)] for s in range(N)]
H=[[sum(W[s][x]*(1-2*((k>>x)&1)) for x in range(N)) for s in range(N)]
   for k in range(256)]

actions=[]
for p in permutations(range(3)):
    for flip in range(N):
        pi=[sum(((x>>i)&1)<<p[i] for i in range(3))^flip for x in range(N)]
        actions.append([sum(((k>>pi[x])&1)<<x for x in range(N)) for k in range(256)])

seen=set()
reps=[]
for a in range(256):
    for b in range(a,256):
        if (a,b) in seen: continue
        reps.append((a,b))
        for perm in actions:
            i,j=sorted((perm[a],perm[b]))
            seen.add((i,j))
            seen.add((255-j,255-i))
print("three-bit readout-pair orbits",len(reps),flush=True)

def pmul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
def padd(p,q,sgn):
    return [(p[i] if i<len(p) else 0)+sgn*(q[i] if i<len(q) else 0)
            for i in range(max(len(p),len(q)))]
def peval(p,x):
    z=0
    for a in reversed(p): z=z*x+a
    return z

def run(a,b):
    B=[x+y for x,y in zip(H[a],H[b])]
    D=[x-y for x,y in zip(H[a],H[b])]
    den2=16**2
    supp=[(8|i if D[i] else i) for i in range(8) if D[i] or B[i]]
    # Polynomial squared singleton numerators in bias order [-1,1].
    P=[[B[i]**2,2*B[i]*D[i],D[i]**2] for i in (1,2,4)]
    P.append([D[0]**2,0,-D[0]**2])
    act=[i for i in range(4) if any(P[i])]
    if any(all(m>>i&1 for i in act) for m in supp): return "common",0,None
    P=[P[i] for i in act]
    V=list(set(tuple(m>>i&1 for i in act) for m in supp))
    V=[v for v in V if not any(w!=v and all(a<=b for a,b in zip(v,w)) for w in V)]
    d=len(act)
    @lru_cache(None)
    def law(u):
        z=[peval(p,u) for p in P]
        c=[0]*d
        best=None
        for h in range(1,151):
            missing=any(k and not j for k,j in zip(z,c))
            w=[k if not j else 0 for k,j in zip(z,c)] if missing else [
                k/(j*j) if k else 0 for k,j in zip(z,c)]
            v=max(V,key=lambda v:sum(x for x,b in zip(w,v) if b))
            c=[x+y for x,y in zip(c,v)]
            if any(k and not j for k,j in zip(z,c)): continue
            e=sum(k*h/j for k,j in zip(z,c) if k)
            q=tuple(F(j,h) for j in c)
            if best is None or e<best[0]: best=e,q
            if e*100<=den2*91: break
            if e==den2 and all(not k or j==h for k,j in zip(z,c)): break
        return best

    def segment(u,v,q,r):
        # q(t)=(1-t)q+t*r is a supported-mask mixture. Multiply
        # 1 - sum A_i(u+(v-u)t)^2/q_i(t) by its nonnegative
        # denominator. Nonnegative Bernstein coefficients certify the
        # whole closed interval (endpoints are separately checked).
        if any(not (x or y) for x,y in zip(q,r)): return False
        fac=[[x,y-x] for x,y in zip(q,r)]
        def mult(skip):
            z=[F(1)]
            for j,f in enumerate(fac):
                if j!=skip: z=pmul(z,f)
            return z
        p=[x*den2 for x in mult(-1)]
        for i,(h,k,l) in enumerate(P):
            sq=[h+k*u+l*u*u,(v-u)*(k+2*l*u),l*(v-u)**2]
            p=padd(p,pmul(sq,mult(i)),-1)
        n=len(p)-1
        return all(sum(p[k]*F(comb(j,k),comb(n,k)) for k in range(j+1))>=0
                   for j in range(n+1))

    stats=0
    def certify(u,v,h):
        nonlocal stats
        eu,q=law(u); ev,r=law(v)
        if max(eu,ev)>den2: return ("point",u,eu,v,ev,q,r)
        if segment(u,v,q,r):
            stats+=1
            return None
        m=(u+v)/2
        em,s=law(m)
        if em<=den2 and segment(u,v,s,s):
            stats+=1
            return None
        if h==8: return ("interval",u,v,em,s)
        return certify(u,m,h+1) or certify(m,v,h+1)
    bad=certify(F(-1),F(1),0)
    return ("uncertified" if bad else "interval law"),stats,bad

counts=Counter()
failed=[]
pieces=0
for a,b in reps:
    tag,k,ex=run(a,b)
    counts[tag]+=1
    pieces+=k
    if ex: failed.append((a,b,ex))
print("all readouts, arbitrary prefix bias and real weights",dict(counts),
      "interval certificates",pieces,"first failures",failed[:12],flush=True)
```
