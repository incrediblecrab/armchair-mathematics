```python
import itertools as it, math, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog, minimize, milp, Bounds, LinearConstraint

# Exact projected LP hulls. Groups have constant recursion weight, NOT
# necessarily permutation-invariant truth tables: symmetrize after reflection.
T=time.monotonic()
class Timeout(Exception): pass
class Gap(Exception): pass
def tick():
    if time.monotonic()-T>265: raise Timeout
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def prim(q):
    den=math.lcm(*(F(x).denominator for x in q))
    a=tuple(int(x*den) for x in q)
    g=math.gcd(*a)
    return tuple(x//g for x in a) if g else a
def directions(V,k):
    E=[tuple(int(i==j) for j in range(k)) for i in range(k)]
    ans=set()
    for v in V:
        ns=E+[prim([x-y for x,y in zip(v,w)]) for w in V if w!=v]
        if k==2: qs=[(a[1],-a[0]) for a in ns]
        else:
            qs=[(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
                for a,b in it.combinations(ns,2)]
        for q in qs:
            if max(q)<=0: q=tuple(-x for x in q)
            if min(q)<0 or not any(q): continue
            q=prim(q)
            if q not in ans and all(dot(q,a)>=0 for a in ns):
                ans.add(q)
    return ans
def kr(n,i,j):
    return sum((-1)**t*math.comb(j,t)*math.comb(n-j,i-t)
               for t in range(max(0,i+j-n),min(i,j)+1))
def ideals(types,k):
    hi=[t for t in types if sum(t)>1]
    result=set()
    for order in it.permutations(range(k)):
        pre=[tuple(it.accumulate(t[i] for i in order)) for t in hi]
        req=[sum(1<<j for j,y in enumerate(pre) if y!=x and all(a<=b for a,b in zip(y,x))) for x in pre]
        ids=[0]
        for j in sorted(range(len(hi)),key=lambda j:sum(pre[j])):
            ids += [v|(1<<j) for v in ids if v&req[j]==req[j]]
        result.update(ids)
    return hi,sorted(result)
def cert(a,J):
    # For group g, use expected COUNT of its indices rather than an individual
    # inclusion probability. Cauchy then tests the sum of aggregate squares/counts.
    if sum(a)<=1: return True,None
    active=[i for i,t in enumerate(a) if t]
    aa=[a[i] for i in active]
    ss=set(tuple(x[i] for i in active) for x in J)
    M=[s for s in ss if not any(t!=s and all(x<=y for x,y in zip(s,t)) for t in ss)]
    def test(w):
        h=sum(w)
        p=[sum(t*m[i] for t,m in zip(w,M))/F(h) for i in range(len(aa))]
        return all(p) and sum(x*x/y for x,y in zip(aa,p))<=1
    if test([1]*len(M)): return True,None
    for j in range(len(M)):
        if test([int(i==j) for i in range(len(M))]): return True,None
    D=np.array(M,dtype=float); a0=np.array(aa,dtype=float)
    def val(w):
        p=np.maximum(w@D,1e-14)
        return sum(a0*a0/p), -D@((a0/p)**2)
    res=minimize(val,np.ones(len(M))/len(M),jac=True,bounds=[(0,1)]*len(M),
                 constraints=[dict(type='eq',fun=lambda w:w.sum()-1,jac=lambda w:np.ones(len(w)))],
                 method='SLSQP',options={'ftol':1e-13,'maxiter':160})
    w=np.maximum(res.x,0)
    for den in [24,1000,1000000,1000000000]:
        q=[F(float(x)).limit_denominator(den) for x in w]
        if any(q) and test(q): return True,None
    rr=a0/np.maximum(w@D,1e-14)
    r=[F(0)]*len(a)
    for i,x in zip(active,rr/max(rr)): r[i]=F(float(x)).limit_denominator(10000)
    if dot(a,r)**2>max(dot(j,[x*x for x in r]) for j in J): return False,prim(r)
    return False,None

def search(sizes):
    k=len(sizes)
    units=[tuple(int(i==j) for j in range(k)) for i in range(k)]
    grid=list(it.product(*(range(s+1) for s in sizes)))
    types=units+[x for x in grid if sum(x)>1 and sum(x)%2]
    hi,ids=ideals(types,k)
    H0=np.array([[math.prod(kr(n,i,j) for n,i,j in zip(sizes,t,g)) for t in types] for g in grid])
    calls=0
    for z in ids:
        tick()
        inds=list(range(k))+[k+i for i in range(len(hi)) if z>>i&1]
        J=[types[i] for i in inds]
        if sizes in J: continue  # full-budget monomial: Parseval
        H=H0[:,inds]
        V=set(units); cache=set()
        while True:
            fresh=set()
            for q in directions(V,k)-cache:
                tick()
                cache.add(q); calls+=1
                obj=tuple(q[i]*sizes[i] for i in range(k))+(0,)*(len(J)-k)
                lp=linprog(-np.array(obj),A_ub=H,b_ub=np.ones(len(grid)),bounds=(None,None),method='highs')
                assert lp.success
                # Recover and verify primal AND dual in Q, without relying on
                # floating-point LP choices for any exclusion.
                sol=[F(float(x)).limit_denominator(1000000) for x in lp.x]
                lam=[F(-float(x)).limit_denominator(1000000) for x in lp.ineqlin.marginals]
                d=math.lcm(*(x.denominator for x in sol))
                e=math.lcm(*(x.denominator for x in lam))
                u=np.array([int(x*d) for x in sol],dtype=object)
                y=np.array([int(x*e) for x in lam],dtype=object)
                assert min(y)>=0 and max(H@u)<=d and tuple(y@H)==tuple(e*x for x in obj)
                assert sum(lam)==dot(obj,sol)
                v=tuple(abs(sol[i])*sizes[i] for i in range(k))
                assert dot(v,q)==sum(lam)
                if dot(q,v)<=max(dot(q,s) for s in V): continue
                ok,r=cert(v,J)
                if not ok:
                    print('noncertified relaxation vertex:',sizes,'r',r,'aggregates',v,
                          'polynomial',[(j,str(c)) for j,c in zip(J,sol) if c],flush=True)
                    if r:
                        # Try lifting this rational direction to an actual odd gate.
                        n=sum(sizes); N=1<<n
                        groupbits=[]; shift=0
                        for m in sizes:
                            groupbits.append(((1<<m)-1)<<shift); shift+=m
                        sg=[np.sign(float(sol[i])) or 1 for i in range(k)]
                        cost=max(dot(j,[t*t for t in r]) for j in J)
                        xs=np.arange(N//2)
                        gain=np.array([sum(int(s)*w*(m-2*(int(x)&bits).bit_count()) for s,w,m,bits in zip(sg,r,sizes,groupbits)) for x in xs])
                        ban=[s for s in range(N) if s.bit_count()%2 and sum((s&b).bit_count()*w*w for b,w in zip(groupbits,r))>cost]
                        char=np.array([[(-1)**((int(x)&s).bit_count()) for x in xs] for s in ban])
                        cst=[] if not ban else [LinearConstraint(char,char.sum(axis=1)/2,char.sum(axis=1)/2)]
                        fit=milp(2*gain.astype(float),integrality=np.ones(len(xs)),bounds=Bounds(0,1),
                                 constraints=cst,options={'time_limit':min(9.,max(1.,264-(time.monotonic()-T)))})
                        if fit.x is not None:
                            b=np.rint(fit.x).astype(int); f=1-2*b
                            g=int(gain@f)
                            if (not ban or np.all(char@f==0)) and g>0 and g*g>cost*(N//2)**2:
                                print('EXACT BOOLEAN WIN',sizes,r,'input reflections',sg,'budget',cost,
                                      'half mask',hex(sum(int(t)<<i for i,t in enumerate(b))),'gain',F(g,N//2),flush=True)
                            else: print('no winning Boolean incumbent',flush=True)
                    raise Gap
                fresh.add(v)
            if not fresh: break
            V|=fresh
            V={v for v in V if not any(v!=w and all(x<=y for x,y in zip(v,w)) for w in V)}
    print('EXACT',sizes,'ideals',len(ids),'certified LP queries',calls,flush=True)

try:
    for n,k in [(7,2),(8,2),(7,3),(8,3),(9,2)]:
        try:
            for sizes in it.combinations_with_replacement(range(1,n),k):
                if sum(sizes)==n: search(sizes)
            print('COMPLETE',n,k,flush=True)
        except Gap: pass
except Timeout:
    print('time limit: only count completed cases')
```
