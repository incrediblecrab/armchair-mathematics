```python
# Test the J4 cyclic-target hypothesis on its maximal subgroup L=PSU3(11):2.
# Compute k_L exactly, not k_J4: k_L is a certified lower bound in J4.
# Every mixed {2,11}-element in L fixes a unique isotropic line, because
# its order-11 power does. Thus its L-class meets the line stabilizer P
# in one P-class, and every cyclic root of it is also in P.
import numpy as np
from math import gcd

p = 11
f = np.arange(121)
re, im = f % p, f // p
def ff(a,b): return a % p + p*(b % p)
add = ff(re[:,None]+re, im[:,None]+im)
mul = ff(re[:,None]*re-im[:,None]*im, re[:,None]*im+im[:,None]*re)
bar = ff(re,-im)
neg = ff(-re,-im)
norm = mul[f,bar]
assert np.all(norm<11)
def fp(x,k):
    y = 1
    while k:
        if k&1: y = mul[y,x]
        x = mul[x,x]; k //= 2
    return y
a = next(j for j in range(1,121) if all(fp(j,120//q)!=1 for q in (2,3,5)))
alpha = [fp(a,21*j) for j in range(40)]
scale = np.array([4*[0]]) if False else np.array([fp(a,12*j) for j in range(40)])
assert len(set(alpha))==40 and np.all(scale<11)
alpha = np.array(alpha)

# J is the antidiagonal Hermitian form with all three entries 1,
# i^2=-1. P consists of U(x,t) D(a)^k sigma^e modulo scalars,
# U12=-bar(x), U23=x, U13=-N(x)/2+i*t,
# D(a)=diag(a,bar(a)/a,1/bar(a)), sigma=field conjugation.
M = 121*11
B = M*40*2
inf = M
pts = np.arange(M+1,dtype=np.int32)
allp = np.arange(B,dtype=np.int32)
def enc(x,t,k,e): return x+121*(t+11*(k+40*e))
def dec(u): return u%121,u//121%11,u//M%40,u//(40*M)
def times(u,v):
    x,t,k,e = dec(np.asarray(u))
    y,b,l,d = dec(np.asarray(v))
    y = mul[alpha[k],np.where(e,bar[y],y)]
    return enc(add[x,y],(t+(1-2*e)*scale[k]*b-im[mul[bar[x],y]])%11,
               (k+(1+10*e)*l)%40,e^d)
def pw(x,k):
    y = 0
    while k:
        if k&1: y = times(y,x)
        x = times(x,x); k //= 2
    return y
pi = pw(allp,B-1)
assert np.all(times(pi,allp)==0) and np.all(times(allp,pi)==0)
N = (M+1)*B
order = np.full(B,B,dtype=np.int64)
for q in (2,5,11):
    for d in np.unique(order):
        d = int(d)
        sel = allp[order==d]
        while d%q==0 and len(sel):
            d //= q
            sel = sel[pw(sel,d)==0]
            order[sel] = d

# Weyl matrix W interchanges first/third coordinates and negates the second.
# On U(x,t)e3=(y,x,1) it gives (1,-x,y).
W = np.empty(M+1,dtype=np.int32)
W[0],W[inf] = inf,0
for l in range(1,M):
    x,t,_,_ = dec(l)
    y = ff(-6*norm[x],t)
    yi = fp(y,119)
    W[l] = enc(mul[neg[x],yi],im[yi],0,0)
assert np.array_equal(W[W],pts)
def aff(u,v):
    return np.where(v==inf,inf,times(u,np.minimum(v,M-1))%M)
def trans(l,v):   # transporter infinity -> l
    return np.where(l==inf,v,aff(np.minimum(l,M-1),W[v]))
def untrans(l,v):
    return np.where(l==inf,v,W[aff(pi[np.minimum(l,M-1)],v)])

probe = np.array([0,1,11],dtype=np.int32)
def keys(v): return v[...,0].astype(np.int64)+(M+1)*(v[...,1].astype(np.int64)+(M+1)*v[...,2])
keysP = keys(aff(allp[:,None],probe))
ki = np.argsort(keysP)
sortedkeys = keysP[ki]
assert np.all(np.diff(sortedkeys)>0)

# Enumerate all P-classes with order divisible by 22, including every
# possible cyclic root. Print representatives as (x,t,k,e).
labels = np.full(B,-1,dtype=int)
classes = []
for s in allp[(order%22)==0]:
    if labels[s]>=0: continue
    orbit = np.unique(times(pi,times(s,allp)))
    c = len(classes)
    assert np.all(labels[orbit]<0)
    labels[orbit] = c
    classes.append((int(s),orbit))
print("SU field primitive a =",int(a),"|P|",B,"|L|",N,flush=True)
print("Local root-class census (id,order,representative,|C_L(s)|):",
      [(j,int(order[s]),tuple(map(int,dec(s))),B//len(orb))
       for j,(s,orb) in enumerate(classes)],flush=True)

for c,(s,orb) in enumerate(classes):
    n = int(order[s])
    if n%22 or (n//11)&(n//11-1): continue
    roots = []
    for d,(v,vo) in enumerate(classes):
        ar = next((i for i in range(1,int(order[v])) if labels[pw(v,i)]==c),None)
        if ar is not None: roots.append((d,ar))
    # Take the 11-part as a target in <s>, not just somewhere in C_L(s).
    b = n//11
    h = int(pw(s,b))
    assert order[h]==11
    hp = aff(h,pts)
    central = allp[times(h,allp)==times(allp,h)]
    # For fixed h, its P-centralizer permutes the possible fixed lines
    # of c'. Process one line per orbit with its exact multiplicity.
    unseen = np.ones(M+1,dtype=bool)
    total = 0
    for l in pts:
        if not unseen[l]: continue
        lines = np.unique(aff(central,l))
        assert np.all(unseen[lines])
        unseen[lines] = False
        t = trans(l,pts)
        ti = untrans(l,pts)
        assert np.array_equal(t[ti],pts) and t[inf]==l
        hit = 0
        for start in range(0,len(orb),96):
            z = orb[start:start+96]
            # g=t*z*t^-1*h. Count precisely those products conjugate to s.
            g = t[aff(z[:,None],ti[hp])]
            fixed = g==pts
            ii = np.flatnonzero(fixed.sum(axis=1)==1)
            if not len(ii): continue
            j = fixed[ii].argmax(axis=1)[:,None]
            vals = untrans(j,g[ii[:,None],trans(j,probe)])
            ks = keys(vals)
            ind = np.searchsorted(sortedkeys,ks)
            assert np.all(ind<B) and np.all(sortedkeys[ind]==ks)
            hit += int(np.count_nonzero(labels[ki[ind]]==c))
        total += len(lines)*hit
    assert 0<=total<=(M+1)*len(orb)
    # Independent explicit collision inside <s>, if two powers suffice.
    within = [(i,(i+b)%n) for i in range(n)
              if labels[pw(s,i)]==c and labels[pw(s,(i+b)%n)]==c]
    print("EXACT SUBGROUP, NOT FULL J4",
          (c,c,1,b,tuple(map(int,dec(h))),total),
          "order",n,"roots",roots,"cyclic witness exponents",within[:1],
          "J4 lower bound",total,flush=True)
```
